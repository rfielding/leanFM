#!/usr/bin/env python3
"""A busy day of IslandUploads, simulated (spec/IslandUploads.leanfm, protocols Upload and Process): many uploads at once, each followed
by its processing (protocol Process: the image is labelled and, when the label finds a face, sent to
celebrity detection; in parallel its text is extracted and, when there is text, translated).

Every piece of work in flight slows the others the way the Universal Scalability Law says: with N
uploads in flight (from UploadStart until Processed), one piece of work of a task advances at
    rate(N) = lambda / (1 + sigma (N - 1) + kappa N (N - 1))   bytes per ms,
so the task's total throughput N rate(N) rises, flattens (contention, sigma) and falls again
(crosstalk, kappa). The simulation is deterministic (a fixed seed) and steps time in 5 ms, so the same
log comes out every run. It writes one LeanFM event line per message to logs/events.log under the
project root (selfhost.project.logs), each upload its own session, times in nanoseconds.

With --limit N the shard admits at most N uploads at once: the rest wait, UploadStart answered by
UploadStarted only when admitted. Processed carries ms, the time from UploadStart to Processed.

Usage: busy_log.py [--uploads N] [--limit N] [--out PATH]
"""
import argparse
import json
import os
import random

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# bytes per ms of one piece of work alone, and the USL's contention and crosstalk
TASKS = {"upload": 2000.0, "label": 3000.0, "celebrity": 1500.0, "extract": 2500.0, "translate": 1000.0}
SIGMA, KAPPA = 0.15, 0.01
PART = 1 << 20  # bytes per upload part
T0 = 1795900000000000000  # the run's first nanosecond
STEP = 5  # ms per simulation step


def rate(task, n):
    return TASKS[task] / (1 + SIGMA * (n - 1) + KAPPA * n * (n - 1))


def simulate(uploads, seed=7, limit=None):
    rng = random.Random(seed)
    # arrivals ramp up and back down, so the run passes through every load from 1 to its peak
    arrivals, t = [], 0.0
    for i in range(uploads):
        phase = i / uploads
        gap = 2600.0 - 1900.0 * (1 - abs(2 * phase - 1))  # ms between arrivals: wide, then narrow, then wide
        t += rng.expovariate(1.0 / gap)
        size = int(rng.uniform(0.2, 4.0) * PART)
        arrivals.append((int(t) // STEP * STEP, f"u{i + 1}", size, rng.random() < 0.4, rng.random() < 0.5))
    lines, seq = [], [0]

    def emit(ms, session, src, dst, label, cause=None, fields=None):
        seq[0] += 1
        e = {"type": "leanFM", "id": f"{session}:{seq[0]}", "ts": str(T0 + ms * 1000000), "session": session,
             "from": src, "to": dst, "label": label, "protocol": "Upload" if label.startswith("Upload") else "Process"}
        if cause:
            e["cause"] = cause
        if fields:
            e["fields"] = fields
        lines.append((ms, seq[0], e))
        return e["id"]

    def act(ms, session, label):
        seq[0] += 1
        e = {"type": "leanFM", "id": f"{session}:{seq[0]}", "ts": str(T0 + ms * 1000000), "session": session,
             "at": "Shard", "act": True, "label": label, "protocol": "Process"}
        lines.append((ms, seq[0], e))

    # each upload: a queue of work items, run one stage at a time; parallel branches advance together
    active = {}  # session -> state
    pending = list(arrivals)
    waiting = []  # arrived, not yet admitted: (arrival ms, session, size, face, text, UploadStart id)
    now = 0
    while pending or active or waiting:
        while pending and pending[0][0] <= now:
            at, s, size, face, text = pending.pop(0)
            u = emit(now, s, "Browser", "Shard", "UploadStart", fields={"requestId": s})
            waiting.append((now, s, size, face, text, u))
        # admission: the shard answers UploadStarted only while fewer than `limit` uploads are in flight
        while waiting and (limit is None or len(active) < limit):
            arrived, s, size, face, text, u = waiting.pop(0)
            emit(now, s, "Shard", "Browser", "UploadStarted", cause=u, fields={"requestId": s, "offset": "0"})
            active[s] = {"size": size, "face": face, "text": text, "stage": "upload", "u": u, "arrived": arrived,
                         "work": {"upload": {"left": float(min(PART, size)), "sent": 0, "req": None}}}
            active[s]["work"]["upload"]["req"] = emit(now, s, "Browser", "Shard", "UploadPart",
                                                      fields={"offset": "0", "bytes": str(min(PART, size))})
        n = len(active)
        for s in list(active):
            st = active[s]
            for task, w in list(st["work"].items()):
                w["left"] -= rate(task, n) * STEP
                if w["left"] > 0:
                    continue
                del st["work"][task]
                if task == "upload":
                    w["sent"] = w.get("sent", 0)
                    sent = st.get("sent", 0) + min(PART, st["size"] - st.get("sent", 0))
                    st["sent"] = sent
                    emit(now, s, "Shard", "Browser", "UploadPartAck", cause=w["req"], fields={"offset": str(sent)})
                    if sent < st["size"]:
                        part = min(PART, st["size"] - sent)
                        req = emit(now, s, "Browser", "Shard", "UploadPart", fields={"offset": str(sent), "bytes": str(part)})
                        st["work"]["upload"] = {"left": float(part), "req": req}
                    else:
                        f = emit(now, s, "Browser", "Shard", "UploadFinish", fields={"requestId": s})
                        emit(now, s, "Shard", "Browser", "UploadResponse", cause=f, fields={"requestId": s})
                        for t2, msg, worker in (("label", "LabelRequest", "Labeler"), ("extract", "ExtractRequest", "Extractor")):
                            req = emit(now, s, "Shard", worker, msg, fields={"task": t2, "bytes": str(st["size"])})
                            st["work"][t2] = {"left": float(st["size"]), "req": req}
                else:
                    result = {"label": ("LabelResult", "Labeler"), "celebrity": ("CelebrityResult", "Celebrity"),
                              "extract": ("ExtractResult", "Extractor"), "translate": ("TranslateResult", "Translator")}[task]
                    extra = {"face": "true" if st["face"] else "false"} if task == "label" else \
                        {"text": "true" if st["text"] else "false"} if task == "extract" else {}
                    emit(now, s, result[1], "Shard", result[0], cause=w["req"], fields={"task": task, **extra})
                    follow = {"label": ("celebrity", "CelebrityRequest", "Celebrity", st["face"]),
                              "extract": ("translate", "TranslateRequest", "Translator", st["text"])}.get(task)
                    if follow and not follow[3]:
                        act(now, s, "NoFace" if follow[0] == "celebrity" else "NoText")
                    if follow and follow[3]:
                        size = st["size"] // 8 if follow[0] == "translate" else st["size"]
                        req = emit(now, s, "Shard", follow[2], follow[1], fields={"task": follow[0], "bytes": str(size)})
                        st["work"][follow[0]] = {"left": float(size), "req": req}
            if not st["work"]:
                # the time the user waited, from UploadStart to Processed, queue included
                emit(now, s, "Shard", "Browser", "Processed", cause=st["u"], fields={"ms": str(now - st["arrived"])})
                del active[s]
        now += STEP
    lines.sort(key=lambda x: (x[0], x[1]))
    return [e for _, _, e in lines]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--uploads", type=int, default=240)
    ap.add_argument("--out", default=os.path.join(ROOT, "logs", "events.log"))
    ap.add_argument("--limit", type=int, default=None, help="admit at most this many uploads at once; the rest queue")
    a = ap.parse_args()
    events = simulate(a.uploads, limit=a.limit)
    os.makedirs(os.path.dirname(a.out), exist_ok=True)
    with open(a.out, "w") as f:
        for e in events:
            f.write(json.dumps(e, separators=(",", ":")) + "\n")
    print(f"ok: {len(events)} event lines of {a.uploads} uploads" + (f", at most {a.limit} at once," if a.limit else "") + f" written to {os.path.relpath(a.out, ROOT)}")


if __name__ == "__main__":
    main()

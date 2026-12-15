#!/usr/bin/env python3
"""leanfm-mcp --stdio --through (selfhost.mcp.through): a relay over pipes to a child copy of the
executable, started again when the executable on disk changes. No socket is opened.

Through a relay started from a copy of leanfm-mcp, initialize and tools/list are answered by a child;
a notification writes nothing; a line that is not JSON gets -32700; after the copy is replaced with a
newer file the next request is answered by a new child (server_info names the newer build); with the
copy removed a request waits LEANFM_THROUGH_WAIT_SECONDS=3 and is answered with an error naming the
executable, Stalled written on standard error, and the relay keeps running; with the copy restored while
a request waits, that request is answered and Resumed is written; leanfm-mcp without --stdio, --through twice and a bad
LEANFM_THROUGH_WAIT_SECONDS exit 2; when standard input ends the relay exits 0.
"""
import json
import os
import select
import shutil
import subprocess
import tempfile
import threading
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")


def read_line(proc, timeout):
    ready, _, _ = select.select([proc.stdout], [], [], timeout)
    assert ready, f"no answer within {timeout} s"
    return proc.stdout.readline()


def main():
    tmp = tempfile.mkdtemp(prefix="through-", dir=os.path.join(ROOT, ".cache"))
    copy = os.path.join(tmp, "leanfm-mcp")
    shutil.copy2(EXE, copy)
    err_path = os.path.join(tmp, "stderr.log")
    with open(err_path, "w") as err:
        proc = subprocess.Popen([copy, "--stdio", "--through", "--root", ROOT], stdin=subprocess.PIPE,
                                stdout=subprocess.PIPE, stderr=err, text=True, cwd=ROOT,
                                env={**os.environ, "LEANFM_THROUGH_WAIT_SECONDS": "3"})
    n = [0]

    def ask(method, params=None, timeout=60):
        n[0] += 1
        msg = {"jsonrpc": "2.0", "id": n[0], "method": method}
        if params is not None:
            msg["params"] = params
        proc.stdin.write(json.dumps(msg) + "\n"); proc.stdin.flush()
        reply = json.loads(read_line(proc, timeout))
        assert reply.get("id") == n[0], reply
        return reply

    def child():
        """The answering child: the build it started from and when it started."""
        sc = ask("tools/call", {"name": "server_info", "arguments": {}})["result"]["structuredContent"]
        return sc["builtAt"], sc["startedAt"]

    try:
        r = ask("initialize", {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "t", "version": "1"}})
        assert r["result"]["serverInfo"]["name"] == "leanfm", r
        proc.stdin.write(json.dumps({"jsonrpc": "2.0", "method": "notifications/initialized"}) + "\n"); proc.stdin.flush()
        r = ask("tools/list")
        assert any(t["name"] == "session_ctl" for t in r["result"]["tools"]), r
        print("ok: through the relay, initialize and tools/list are answered by a child, and a notification writes nothing")
        proc.stdin.write("not json\n"); proc.stdin.flush()
        bad = json.loads(read_line(proc, 30))
        assert bad["error"]["code"] == -32700, bad
        print("ok: a line that is not JSON gets -32700 through the relay")
        first = child()
        time.sleep(1.1)
        shutil.copy2(EXE, copy + ".new"); os.utime(copy + ".new"); os.replace(copy + ".new", copy)
        t0 = time.time()
        second = child()
        assert second != first, (first, second)
        print(f"ok: after the executable is replaced, the next request is answered by a new child ({time.time() - t0:.1f} s)")
        os.rename(copy, copy + ".away")
        time.sleep(1.1)
        t0 = time.time()
        r = ask("ping", timeout=30)
        took = time.time() - t0
        assert "error" in r and copy in r["error"]["message"], r
        print(f"ok: with the executable gone a request waits ({took:.1f} s) and is answered with an error naming it")
        # restored while a request waits: the request is held, then answered
        threading.Timer(1.0, lambda: (os.rename(copy + ".away", copy), os.utime(copy))).start()
        r = ask("ping", timeout=30)
        assert r.get("result") == {}, r
        print("ok: with the executable restored while a request waits, the request is answered")
        proc.stdin.close()
        assert proc.wait(timeout=30) == 0
        print("ok: when standard input ends the relay exits 0")
    finally:
        if proc.poll() is None:
            proc.kill(); proc.wait()
    log = open(err_path).read()
    assert '"label":"Stalled"' in log and '"label":"Resumed"' in log, log[-800:]
    print("ok: the wait is written as Stalled and Resumed on standard error")
    for args, env, needle in [([], {}, "--stdio"), (["--stdio", "--through", "--through"], {}, "--through given twice"),
                              (["--stdio", "--through"], {"LEANFM_THROUGH_WAIT_SECONDS": "soon"}, "LEANFM_THROUGH_WAIT_SECONDS")]:
        p = subprocess.run([EXE] + args, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60,
                           env={**os.environ, **env}, cwd=ROOT)
        assert p.returncode == 2 and needle in p.stderr, (args, p.returncode, p.stderr)
    print("ok: no --stdio, --through twice and a bad LEANFM_THROUGH_WAIT_SECONDS exit 2, naming the cause")
    shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()

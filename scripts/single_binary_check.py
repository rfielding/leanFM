#!/usr/bin/env python3
"""The single binary serves with no checkout beside it, and refuses a damaged or unsafe bundle
(selfhost.build.single-binary). Run by make single-binary-check after make single-binary."""
import hashlib
import json
import os
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SINGLE = os.path.join(ROOT, "dist", "leanfm-mcp")
PLAIN = os.path.join(ROOT, ".lake", "build", "bin", "leanfm-mcp")
MAGIC = b"LEANFMBUNDLE0001"
PING = "protocol Hello (A, B) {\n  Ping from A to B;\n}\n"
LATE = "protocol Late (A, B) {\n  Ask from A to B;\n  Tell from B to A;\n}\n"


def fail(msg):
    print(f"FAIL: {msg}", file=sys.stderr)
    sys.exit(1)


def static(path):
    """No PT_INTERP and no PT_DYNAMIC program header: nothing is loaded at run time."""
    with open(path, "rb") as f:
        head = f.read(64)
        phoff, = struct.unpack_from("<Q", head, 0x20)
        size, count = struct.unpack_from("<HH", head, 0x36)
        f.seek(phoff)
        table = f.read(size * count)
    return all(struct.unpack_from("<I", table, i * size)[0] not in (2, 3) for i in range(count))


class Stdio:
    def __init__(self, exe, args, cwd, home):
        env = {"PATH": os.environ.get("PATH", ""), "HOME": home}
        self.p = subprocess.Popen([exe, "--stdio", *args], cwd=cwd, env=env, stdin=subprocess.PIPE,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        self.n = 0

    def rpc(self, method, params=None):
        self.n += 1
        msg = {"jsonrpc": "2.0", "id": self.n, "method": method, "params": params or {}}
        self.p.stdin.write(json.dumps(msg) + "\n")
        self.p.stdin.flush()
        while True:
            line = self.p.stdout.readline()
            if not line:
                fail(f"{method}: the server ended: {self.p.stderr.read()[-2000:]}")
            j = json.loads(line)
            if j.get("id") == self.n:
                if "error" in j:
                    fail(f"{method}: {j['error']}")
                return j["result"]

    def tool(self, name, args):
        r = self.rpc("tools/call", {"name": name, "arguments": args})
        if r.get("isError"):
            fail(f"{name}: {r['content'][0]['text'][:300]}")
        return r["content"][0]["text"]

    def close(self):
        self.p.stdin.close()
        self.p.wait(timeout=30)


def project(root, name):
    os.makedirs(os.path.join(root, "spec"))
    open(os.path.join(root, "spec", "Ping.leanfm"), "w").write(PING)
    open(os.path.join(root, "manifest.json"), "w").write(json.dumps({"display_name": name, "protocol": "spec/Ping.leanfm"}))


def serves(tmp):
    if not static(SINGLE):
        fail("dist/leanfm-mcp has a dynamic section")
    home, work, proj = (os.path.join(tmp, d) for d in ("home", "work", "proj"))
    os.makedirs(home)
    os.makedirs(work)
    project(proj, "SingleCheck")
    s = Stdio(SINGLE, ["--project", proj], work, home)
    s.rpc("initialize", {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "check", "version": "1"}})
    pdf = s.rpc("resources/read", {"uri": "leanfm://project/book/main.pdf"})["contents"][0]
    if not pdf.get("blob", "").startswith("JVBER"):
        fail("main.pdf was not served from the bundle")
    spec = s.rpc("resources/read", {"uri": "leanfm://project/specification/SelfHosting.lean"})["contents"][0]["text"]
    if "selfhost.build.single-binary" not in spec:
        fail("SelfHosting.lean was not served from the bundle")
    if "ok" not in s.tool("session_check", {"lean": PING}):
        fail("a protocol sent as text was not checked")
    # written after the server started: read from disk on the call
    open(os.path.join(proj, "spec", "Late.leanfm"), "w").write(LATE)
    if "ok" not in s.tool("session_check", {"project": "SingleCheck", "file": "spec/Late.leanfm"}):
        fail("a protocol written into the project after start was not checked")
    s.close()
    dirs = os.listdir(os.path.join(home, ".cache", "leanfm"))
    if len(dirs) != 1 or not os.path.exists(os.path.join(home, ".cache", "leanfm", dirs[0], ".leanfm-bundle")):
        fail(f"the bundle was not extracted to one complete directory: {dirs}")
    stamp = os.path.getmtime(os.path.join(home, ".cache", "leanfm", dirs[0], ".leanfm-bundle"))
    s = Stdio(SINGLE, [], work, home)
    s.rpc("initialize", {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "check", "version": "1"}})
    s.close()
    if os.listdir(os.path.join(home, ".cache", "leanfm")) != dirs or \
            os.path.getmtime(os.path.join(home, ".cache", "leanfm", dirs[0], ".leanfm-bundle")) != stamp:
        fail("a second start did not reuse the extracted directory")
    print("ok: dist/leanfm-mcp is static, serves the book and specs from its bundle outside a checkout, "
          "checks text and a file written after it started, and a second start reuses the extraction")


def entry(path, data):
    name = path.encode()
    return struct.pack("<Q", len(name)) + name + struct.pack("<Q", len(data)) + data


def crafted(tmp, label, body, why, start_shift=0, hash_text=None):
    exe = os.path.join(tmp, f"leanfm-mcp-{label}")
    base = open(PLAIN, "rb").read()
    start = len(base) + start_shift
    h = hash_text if hash_text is not None else hashlib.sha256(body).hexdigest()[:16].encode()
    open(exe, "wb").write(base + body + MAGIC + struct.pack("<Q", start) + h)
    os.chmod(exe, 0o755)
    home, work = os.path.join(tmp, f"home-{label}"), os.path.join(tmp, f"work-{label}")
    os.makedirs(home)
    os.makedirs(work)
    p = subprocess.run([exe, "--stdio"], cwd=work, env={"PATH": os.environ.get("PATH", ""), "HOME": home},
                       stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
    if p.returncode != 2 or why not in p.stderr:
        fail(f"{label}: expected exit 2 naming {why!r}, got {p.returncode}: {p.stderr[-500:]}")
    if os.path.exists(os.path.join(home, ".cache")):
        fail(f"{label}: something was written under HOME")
    os.unlink(exe)


def refuses(tmp):
    crafted(tmp, "dotdot", entry("a/../../evil", b"x"), "unsafe path")
    crafted(tmp, "absolute", entry("/tmp/evil", b"x"), "unsafe path")
    long = struct.pack("<Q", 1) + b"a" + struct.pack("<Q", 10**9) + b"x"
    crafted(tmp, "overrun", long, "runs past the trailer")
    crafted(tmp, "hash", entry("ok", b"x"), "not 16 hex digits", hash_text=b"ZZZZZZZZZZZZZZZZ")
    crafted(tmp, "start", entry("ok", b"x"), "past its trailer", start_shift=10**9)
    print("ok: a bundle with a .. path, an absolute path, a length past the trailer, a non-hex hash or a "
          "start past the trailer stops the server at startup naming it, with nothing written under HOME")


def plain(tmp):
    home, work = os.path.join(tmp, "home-plain"), os.path.join(tmp, "work-plain")
    os.makedirs(home)
    os.makedirs(work)
    s = Stdio(PLAIN, [], work, home)
    s.rpc("initialize", {"protocolVersion": "2025-06-18", "capabilities": {}, "clientInfo": {"name": "check", "version": "1"}})
    s.tool("session_check", {"lean": PING})
    s.close()
    if os.path.exists(os.path.join(home, ".cache")):
        fail("the ordinary build wrote under HOME")
    print("ok: the ordinary leanfm-mcp, carrying no bundle, serves where it starts and writes nothing under HOME")


def main():
    for exe in (SINGLE, PLAIN):
        if not os.path.exists(exe):
            fail(f"{os.path.relpath(exe, ROOT)} is missing; run make single-binary")
    tmp = tempfile.mkdtemp(prefix="leanfm-single-")
    try:
        serves(tmp)
        refuses(tmp)
        plain(tmp)
    finally:
        shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    main()

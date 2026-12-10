#!/usr/bin/env python3
"""Build dist/leanfm-mcp: leanfm-mcp linked statically, with LeanFM's own read-only files appended
as a bundle (selfhost.build.single-binary). Run by make single-binary after lake build leanfm-mcp.

The bundle: for each file, an 8-byte little-endian path length, the UTF-8 path, an 8-byte length and
the bytes; then a 40-byte trailer: LEANFMBUNDLE0001, the entries' start offset (8 bytes, little-endian)
and 16 hex digits of the SHA-256 of the entries. LeanFM/Bundle.lean reads it."""
import hashlib
import os
import platform
import shutil
import struct
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# the book is built, not all of it tracked (book/main.pdf is ignored), so it is taken from disk
BOOK = ["book/main.pdf", "book/main-dark.pdf"]
ROOTS = ["LeanFM/LLMGenerated", "examples", "projects"]
SKIP = ("LeanFM/LLMGenerated/runs/",)
MAGIC = b"LEANFMBUNDLE0001"


def fail(msg):
    print(f"single-binary: {msg}", file=sys.stderr)
    sys.exit(2)


def entries(paths):
    """The bundle's entry bytes for (path, file) pairs."""
    out = bytearray()
    for rel, f in paths:
        name = rel.encode()
        data = Path(f).read_bytes()
        out += struct.pack("<Q", len(name)) + name + struct.pack("<Q", len(data)) + data
    return bytes(out)


def trailer(start, body):
    return MAGIC + struct.pack("<Q", start) + hashlib.sha256(body).hexdigest()[:16].encode()


def bundled_files():
    out = subprocess.run(["git", "ls-files", "-z", "--", *ROOTS], cwd=ROOT, check=True,
                         capture_output=True).stdout.decode().split("\0")
    files = sorted(p for p in out if p and not p.startswith(SKIP) and (ROOT / p).is_file())
    for p in ROOTS:
        if not any(f == p or f.startswith(p + "/") for f in files):
            fail(f"nothing tracked under {p}; check the checkout")
    for p in BOOK:
        if not (ROOT / p).is_file():
            fail(f"{p} is missing; run make book")
    return [(p, ROOT / p) for p in BOOK + files]


def static_link(out):
    prefix = Path(subprocess.run(["lean", "--print-prefix"], cwd=ROOT, check=True,
                                 capture_output=True, text=True).stdout.strip())
    rsp = ROOT / ".lake/build/bin/leanfm-mcp.rsp"
    if not rsp.exists():
        fail(f"{rsp.relative_to(ROOT)} is missing; run lake build leanfm-mcp first")
    words = [w.strip().strip('"') for w in rsp.read_text().split("\n") if w.strip()]
    keep, i = [], 0
    while i < len(words):
        w = words[i]
        # Lean's own glibc sysroot has shared libraries only; the system's static one is used instead
        if w == "--sysroot" or (w == "-L" and i + 1 < len(words) and "glibc" in words[i + 1]):
            i += 2
            continue
        if w in ("-Wl,-Bdynamic", "-l:ld.so") or w.endswith("_nonshared"):
            i += 1
            continue
        keep.append(w)
        i += 1
    gcc = sorted(Path("/usr/lib/gcc/x86_64-linux-gnu").glob("*/libgcc.a"), key=lambda p: p.parent.name)
    args = [str(prefix / "bin/clang"), "-static", "-fuse-ld=lld", f"-B{prefix / 'bin'}", "-o", str(out),
            *keep, f"-L{prefix / 'lib/lean'}", f"-L{prefix / 'lib'}", "-L/usr/lib/x86_64-linux-gnu"]
    if gcc:
        args.append(f"-L{gcc[-1].parent}")
    args.append("-lunwind")
    r = subprocess.run(args, cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        errors = [l for l in r.stderr.splitlines() if "error" in l]
        fail("the static link failed:\n" + "\n".join(errors[:20]))


def main():
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        fail(f"the static build is made on x86_64 Linux, not {platform.system()} {platform.machine()}")
    if not Path("/usr/lib/x86_64-linux-gnu/libc.a").exists():
        fail("the static C library /usr/lib/x86_64-linux-gnu/libc.a is missing (Debian/Ubuntu: libc6-dev)")
    if shutil.which("git") is None:
        fail("git is missing; it lists the files the bundle carries")
    files = bundled_files()
    dist = ROOT / "dist"
    dist.mkdir(exist_ok=True)
    exe = dist / "leanfm-mcp.static"
    static_link(exe)
    out = dist / "leanfm-mcp"
    body = entries(files)
    with open(out, "wb") as f:
        f.write(exe.read_bytes())
        start = f.tell()
        f.write(body)
        f.write(trailer(start, body))
    exe.unlink()
    out.chmod(0o755)
    print(f"dist/leanfm-mcp: {out.stat().st_size // 1_000_000} MB, {len(files)} bundled files "
          f"({len(body) // 1_000_000} MB); point an MCP client at it with --stdio --project DIR")


if __name__ == "__main__":
    main()

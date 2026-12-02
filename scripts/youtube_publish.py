#!/usr/bin/env python3
"""Publish an episode to the owner's YouTube channel (clause selfhost.video.channel).

    python3 scripts/youtube_publish.py --authorize            once: the owner signs in and allows uploads
    python3 scripts/youtube_publish.py VIDEO.mp4              upload with VIDEO.youtube.json, written by its build,
                                                              after the owner types yes (--yes: a script the owner runs)
    python3 scripts/youtube_publish.py VIDEO.mp4 --dry-run    print the request instead of sending it
    python3 scripts/youtube_publish.py video/NAME [--dry-run] the episode's video, as its episode.json names it
    python3 scripts/youtube_publish.py --self-test

The credentials stay outside the repository, in ~/.config/leanfm/ (or LEANFM_CONFIG_DIR):
youtube-client.json is the OAuth client of type "Desktop app" the owner downloads from the Google Cloud
console with the YouTube Data API v3 enabled; youtube-token.json is written by --authorize. Both must be
readable by the owner only (chmod 600). Nothing here prints a secret or a token. Standard library only.
"""
import base64
import hashlib
import http.server
import json
import os
import secrets
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request

SCOPE = "https://www.googleapis.com/auth/youtube.upload"
AUTH_URL = "https://accounts.google.com/o/oauth2/v2/auth"
TOKEN_URL = "https://oauth2.googleapis.com/token"
UPLOAD_URL = "https://www.googleapis.com/upload/youtube/v3/videos?uploadType=resumable&part=snippet,status"
CHUNK = 8 * 1024 * 1024
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def config_dir():
    d = os.environ.get("LEANFM_CONFIG_DIR") or os.path.join(os.path.expanduser("~"), ".config", "leanfm")
    real = os.path.realpath(d)
    if real == ROOT or real.startswith(ROOT + os.sep):
        sys.exit("youtube_publish: credentials are never kept inside the checkout; use ~/.config/leanfm")
    return d


def read_private(path):
    """A credentials file, refused unless only its owner can read it."""
    if not os.path.exists(path):
        sys.exit(f"youtube_publish: {path} is missing; see --help")
    if stat.S_IMODE(os.stat(path).st_mode) & 0o077:
        sys.exit(f"youtube_publish: {path} can be read by others; run chmod 600 {path}")
    return json.load(open(path))


def write_private(path, data):
    os.makedirs(os.path.dirname(path), mode=0o700, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w") as f:
        json.dump(data, f)


def client():
    c = read_private(os.path.join(config_dir(), "youtube-client.json"))
    c = c.get("installed") or c
    if not c.get("client_id") or not c.get("client_secret"):
        sys.exit("youtube_publish: youtube-client.json is not a Desktop app OAuth client (installed.client_id, client_secret)")
    return c


def post_form(url, fields):
    req = urllib.request.Request(url, urllib.parse.urlencode(fields).encode(), {"Content-Type": "application/x-www-form-urlencoded"})
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def authorize():
    """The owner signs in in their own browser; the code comes back to a loopback port (with PKCE)."""
    c = client()
    verifier = secrets.token_urlsafe(64)
    challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest()).rstrip(b"=").decode()
    state = secrets.token_urlsafe(16)
    got = {}

    class Back(http.server.BaseHTTPRequestHandler):
        def do_GET(self):
            q = urllib.parse.parse_qs(urllib.parse.urlparse(self.path).query)
            ok = q.get("state", [""])[0] == state and "code" in q
            if ok:
                got["code"] = q["code"][0]
            self.send_response(200 if ok else 400)
            self.send_header("Content-Type", "text/plain; charset=utf-8")
            self.end_headers()
            self.wfile.write(b"LeanFM may now upload to your channel. You can close this tab." if ok else b"Not authorized.")

        def log_message(self, *a):
            pass

    srv = http.server.HTTPServer(("127.0.0.1", 0), Back)
    redirect = f"http://127.0.0.1:{srv.server_port}"
    url = AUTH_URL + "?" + urllib.parse.urlencode({
        "client_id": c["client_id"], "redirect_uri": redirect, "response_type": "code", "scope": SCOPE,
        "access_type": "offline", "prompt": "consent", "state": state,
        "code_challenge": challenge, "code_challenge_method": "S256"})
    print("Open this address in your browser, sign in to the channel's account and allow uploads:\n")
    print(url, flush=True)
    while "code" not in got:
        srv.handle_request()
    tok = post_form(TOKEN_URL, {"client_id": c["client_id"], "client_secret": c["client_secret"], "code": got["code"],
                                "code_verifier": verifier, "grant_type": "authorization_code", "redirect_uri": redirect})
    if "refresh_token" not in tok:
        sys.exit("youtube_publish: Google returned no refresh token; run --authorize again")
    write_private(os.path.join(config_dir(), "youtube-token.json"), {"refresh_token": tok["refresh_token"]})
    print("authorized: the token is in " + os.path.join(config_dir(), "youtube-token.json") + " (mode 600)")


def access_token():
    c = client()
    t = read_private(os.path.join(config_dir(), "youtube-token.json"))
    return post_form(TOKEN_URL, {"client_id": c["client_id"], "client_secret": c["client_secret"],
                                 "refresh_token": t["refresh_token"], "grant_type": "refresh_token"})["access_token"]


def metadata_for(video):
    """The metadata its own build wrote, checked against the file: an upload never pairs a video with
    another build's metadata."""
    path = os.path.splitext(video)[0] + ".youtube.json"
    if not os.path.exists(path):
        sys.exit(f"youtube_publish: {path} is missing; build the episode first (make video-publish TARGET=...)")
    meta = json.load(open(path))
    digest = hashlib.sha256(open(video, "rb").read()).hexdigest()
    if meta.get("video", {}).get("sha256") != digest:
        sys.exit(f"youtube_publish: {path} was written for another build of {os.path.basename(video)}; build it again")
    return {"snippet": meta["snippet"], "status": meta["status"]}


def confirmed(body, video, yes):
    """The owner's yes, after watching the video: typed at the prompt, or --yes from a script the owner
    runs. Without a terminal and without --yes, nothing is published."""
    if yes:
        return True
    if not sys.stdin.isatty():
        print("youtube_publish: publishing needs its owner's yes: run it in a terminal, or pass --yes", file=sys.stderr)
        return False
    print(f"About to publish publicly to YouTube, not made for kids, at once:\n  {body['snippet']['title']}\n  {video}")
    return input("Have you watched it? Type yes to publish: ").strip().lower() == "yes"


def upload(video, dry, yes=False):
    body = metadata_for(video)
    size = os.path.getsize(video)
    head = {"Content-Type": "application/json; charset=UTF-8", "X-Upload-Content-Type": "video/mp4",
            "X-Upload-Content-Length": str(size)}
    if dry:
        print(json.dumps({"POST": UPLOAD_URL, "headers": head, "body": body, "then": f"PUT {size} bytes of {os.path.basename(video)}"}, indent=1))
        return
    if not confirmed(body, video, yes):
        sys.exit("youtube_publish: not published")
    token = access_token()
    req = urllib.request.Request(UPLOAD_URL, json.dumps(body).encode(), {**head, "Authorization": "Bearer " + token}, method="POST")
    with urllib.request.urlopen(req, timeout=60) as r:
        where = r.headers["Location"]
    sent = 0
    with open(video, "rb") as f:
        while sent < size:
            chunk = f.read(CHUNK)
            end = sent + len(chunk) - 1
            put = urllib.request.Request(where, chunk, {"Content-Length": str(len(chunk)), "Content-Range": f"bytes {sent}-{end}/{size}",
                                                         "Authorization": "Bearer " + token}, method="PUT")
            try:
                with urllib.request.urlopen(put, timeout=300) as r:
                    done = json.load(r)
                    print(f"published: https://youtu.be/{done['id']}  ({done['snippet']['title']})")
                    return
            except urllib.error.HTTPError as e:
                if e.code != 308:  # 308: this chunk is stored, send the next one
                    sys.exit(f"youtube_publish: the upload failed with HTTP {e.code}")
            sent = end + 1
            print(f"  {sent * 100 // size}%", flush=True)


def self_test():
    import tempfile
    tmp = tempfile.mkdtemp()
    os.environ["LEANFM_CONFIG_DIR"] = tmp
    p = os.path.join(tmp, "youtube-token.json")
    write_private(p, {"refresh_token": "x"})
    assert stat.S_IMODE(os.stat(p).st_mode) == 0o600
    os.chmod(p, 0o644)
    try:
        read_private(p); raise AssertionError("a token others can read was accepted")
    except SystemExit as e:
        assert "chmod 600" in str(e)
    os.environ["LEANFM_CONFIG_DIR"] = os.path.join(ROOT, ".cache", "creds")
    try:
        config_dir(); raise AssertionError("credentials inside the checkout were accepted")
    except SystemExit as e:
        assert "never kept inside the checkout" in str(e)
    os.environ["LEANFM_CONFIG_DIR"] = tmp
    video = os.path.join(tmp, "ep.mp4")
    open(video, "wb").write(b"not really a video")
    meta = {"snippet": {"title": "T"}, "status": {"privacyStatus": "public", "selfDeclaredMadeForKids": False},
            "video": {"file": "ep.mp4", "sha256": hashlib.sha256(b"not really a video").hexdigest()}}
    json.dump(meta, open(os.path.join(tmp, "ep.youtube.json"), "w"))
    assert metadata_for(video) == {"snippet": meta["snippet"], "status": meta["status"]}
    open(video, "ab").write(b"!")
    try:
        metadata_for(video); raise AssertionError("metadata for another build was accepted")
    except SystemExit as e:
        assert "another build" in str(e)
    import io
    old = sys.stdin
    sys.stdin = io.StringIO("yes\n")  # not a terminal
    try:
        assert not confirmed({"snippet": {"title": "T"}}, video, False), "an upload without a terminal or --yes was confirmed"
        assert confirmed({"snippet": {"title": "T"}}, video, True)
    finally:
        sys.stdin = old
    print("ok: youtube_publish self-test (private credentials outside the checkout, metadata tied to its own build, nothing published without its owner's yes)")


if __name__ == "__main__":
    a = sys.argv[1:]
    if "--self-test" in a:
        self_test()
    elif "--authorize" in a:
        authorize()
    elif a and not a[0].startswith("-"):
        target = a[0]
        # an episode's directory names its video in episode.json
        if os.path.isdir(target):
            target = os.path.join(target, json.load(open(os.path.join(target, "episode.json")))["video"])
        upload(target, "--dry-run" in a, "--yes" in a)
    else:
        print(__doc__)

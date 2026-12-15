#!/usr/bin/env bash
# Set up LeanFM for Claude Desktop (Linux or macOS): build leanfm-mcp and add a "leanfm" entry to
# Claude Desktop's configuration that starts it over standard input and output with --through, so a
# later rebuild takes effect at the next request (clause selfhost.mcp.through). Safe to rerun after a
# git pull.
#
# Positive: after it succeeds, the configuration's leanfm entry starts this checkout's
#   leanfm-mcp --stdio --through --root <checkout>.
# Negative: it writes no credentials, starts no server and opens no port; it changes only the
#   "leanfm" entry of mcpServers and keeps a backup of the previous configuration next to it.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

if ! command -v lake >/dev/null 2>&1; then
  if [ -x "$HOME/.elan/bin/lake" ]; then
    export PATH="$HOME/.elan/bin:$PATH"
  else
    echo "Installing elan (the Lean toolchain manager) into ~/.elan ..."
    curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
      | sh -s -- -y --default-toolchain none
    export PATH="$HOME/.elan/bin:$PATH"
  fi
fi

echo "Building leanfm-mcp (the first build takes a while) ..."
lake build leanfm-mcp

python3 -I scripts/claude_desktop_config.py --root "$ROOT" --install

cat <<'TXT'

Quit and reopen Claude Desktop, then start a conversation with, for example:

  Use LeanFM's design_with_session_types prompt to design a library-lending service:
  members borrow and return books, a librarian approves holds. Review it with session_review
  until it is clean, show the diagram and each role's typestate, animate 20 members, generate
  the code with session_skeleton, implement it, and conform its logs.

TXT

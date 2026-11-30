#!/usr/bin/env bash
# Run CI's checks in a clean copy of the working tree (clause selfhost.build.ci-clean): the tracked
# and untracked-but-not-ignored files only, so no build output, cache or olean from earlier local
# builds can make a check pass here that fails on a fresh CI runner. Installed dependencies
# (ui/node_modules, .toolchains) are copied, never built state (.lake, ui/dist, .cache).
# The copy lives in .cache/ci-clean under the project root and is replaced on every run.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DEST="$ROOT/.cache/ci-clean/repo"
rm -rf "$DEST"
mkdir -p "$DEST"
cd "$ROOT"
# exactly the files a checkout of this tree would have, plus new files not yet committed
git ls-files -co --exclude-standard -z | tar --null --ignore-failed-read -T - -cf - 2>/dev/null | tar -xf - -C "$DEST"
for dep in ui/node_modules .toolchains; do
  if [[ -d "$ROOT/$dep" ]]; then mkdir -p "$(dirname "$DEST/$dep")"; cp -a "$ROOT/$dep" "$DEST/$dep"; fi
done
cd "$DEST"
git init -q && git add -A && git -c user.name=ci -c user.email=ci@localhost commit -qm clean
echo "ci-clean: a clean copy at $DEST; running CI's steps"
# the steps of .github/workflows, in order
lake build
cp book/main-dark.pdf book/main.pdf
make chatui-check
make validate
make selfhost-check
(cd book/lean && lake build)
lake -d book/lean env lean --run book/lean/NeedhamSchroeder.lean
git diff --exit-code -- book/generated SELF_HOSTING_REVIEW.md LeanFM/LLMGenerated/proofs.json
echo "ok: CI's steps pass in a clean copy"

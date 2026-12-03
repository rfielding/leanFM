#!/usr/bin/env bash
# Run CI's checks in a clean copy of the index (clause selfhost.build.ci-clean): the staged content
# only, so no build output, cache or olean from earlier local
# builds can make a check pass here that fails on a fresh CI runner. Installed dependencies
# (.toolchains) are copied, never built state (.lake, .cache).
# The copy lives in .cache/ci-clean under the project root and is replaced on every run.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
DEST="$ROOT/.cache/ci-clean/repo"
STAMP="$ROOT/.cache/ci-clean/stamp"
cd "$ROOT"
# the clean rebuild only catches what the build setup can break: skip it when that is unchanged
# since a clean copy last passed, but still check what CI's last step checks (FORCE=1 rebuilds)
FP="$(python3 -I scripts/ci_fingerprint.py fingerprint)"
if [[ "${FORCE:-}" != 1 && -f "$STAMP" && "$(cat "$STAMP")" == "$FP" ]]; then
  echo "ci-clean: the build setup is unchanged since a clean copy last passed; skipping the rebuild (FORCE=1 rebuilds)"
  python3 -I scripts/ci_fingerprint.py outputs-staged
  echo "ok: rebuild skipped (build setup unchanged); the outputs CI regenerates are staged"
  exit 0
fi
rm -rf "$DEST"
mkdir -p "$DEST"
cd "$ROOT"
# exactly what a commit of the index would hold: staged content, as GitHub's runner checks out
git checkout-index -a --prefix="$DEST/"
for dep in .toolchains; do
  if [[ -d "$ROOT/$dep" ]]; then mkdir -p "$(dirname "$DEST/$dep")"; cp -a "$ROOT/$dep" "$DEST/$dep"; fi
done
cd "$DEST"
git init -q && git add -A && git -c user.name=ci -c user.email=ci@localhost commit -qm clean
echo "ci-clean: a clean copy at $DEST; running CI's steps"
# the steps of .github/workflows, in order
lake build leanfm-server leanfm-mcp LeanFM
cp book/main-dark.pdf book/main.pdf
make spec-check-test
make validate
make selfhost-check
(cd book/lean && lake build)
lake -d book/lean env lean --run book/lean/NeedhamSchroeder.lean
git diff --exit-code -- book/generated reports/self-hosting-review.md LeanFM/LLMGenerated/proofs.json
echo "$FP" > "$STAMP"
echo "ok: CI's steps pass in a clean copy"

#!/usr/bin/env bash
set -euo pipefail
REPO_ROOT="$(cd "$(dirname "$0")/.." && pwd)"
cd "$REPO_ROOT"

echo "=== 1. Lean 4 pure-kernel check (lean/FarrSquaredLatin.lean) ==="
if command -v lean >/dev/null 2>&1; then
  lean --version
  lean lean/FarrSquaredLatin.lean
  echo "Lean 4 check PASSED."
else
  echo "WARNING: 'lean' not found in PATH; skipping Lean kernel check."
fi

echo "=== 2. Fresh uncached exact integer replay (n = 1..59, all 677,708 partitions) ==="
python3 verify/verify_all.py --lo 1 --hi 59 --dir "$REPO_ROOT/certificates" "$@"
echo "Replay PASSED."

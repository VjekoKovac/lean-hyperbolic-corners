#!/usr/bin/env bash
# Keep the theorem text fixed and alter the extremum only in a temporary challenge.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
test -d .lake/packages
tempdir="$(mktemp -d .lake/mismatch.XXXXXXXX)"
trap 'rm -rf "$tempdir"' EXIT
cp -R HyperbolicCorners HyperbolicCorners.lean Challenge.lean Solution.lean \
  lakefile.toml lake-manifest.json lean-toolchain comparator.json "$tempdir/"
mkdir "$tempdir/.lake"
ln -s "$PWD/.lake/packages" "$tempdir/.lake/packages"
python3 - "$tempdir/Challenge.lean" <<'PY'
from pathlib import Path
import sys
challenge = Path(sys.argv[1])
src = challenge.read_text()
assert src.count('  sSup {a : ℝ') == 1
challenge.write_text(src.replace('  sSup {a : ℝ', '  1 + sSup {a : ℝ'))
PY
echo 'Negative control with the same theorem and M replaced by 1 + M only in Challenge'
echo '$ (cd "$tempdir" && lake comparator --config comparator.json)'
rc=0
(cd "$tempdir" && lake comparator --config comparator.json) > "$tempdir/output" 2>&1 || rc=$?
tail -n 10 "$tempdir/output"
printf 'Comparator exit status = %s\n' "$rc"
[[ $rc -eq 1 ]]
grep -qF "Const does not match between challenge and target 'HyperbolicCorners.M'" "$tempdir/output"
echo 'The altered definition was rejected for the expected reason.'

#!/usr/bin/env bash
# A solution consisting only of the challenge statements must be rejected.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
tempdir="$(mktemp -d)"
trap 'rm -rf "$tempdir"' EXIT
python3 - "$tempdir/control.json" <<'PY'
import json
from pathlib import Path
import sys
config = json.loads(Path("comparator.json").read_text())
config["solution_module"] = config["challenge_module"]
Path(sys.argv[1]).write_text(json.dumps(config))
PY
echo 'Negative control with Challenge as both modules'
echo '$ lake comparator --config "$tempdir/control.json"'
rc=0
lake comparator --config "$tempdir/control.json" > "$tempdir/output" 2>&1 || rc=$?
cat "$tempdir/output"
printf 'Comparator exit status = %s\n' "$rc"
[[ $rc -eq 1 ]]
grep -qF "Illegal axiom detected: 'sorryAx'" "$tempdir/output"
echo 'The unproved candidate was rejected for the expected reason.'

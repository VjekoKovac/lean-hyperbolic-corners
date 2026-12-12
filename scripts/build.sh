#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake --version
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean Axioms.lean | tee "$log"
python3 - "$log" <<'PY'
from pathlib import Path
import re
import sys
entries = re.findall(r"^'([^']+)' depends on axioms: \[(.*?)\]$", Path(sys.argv[1]).read_text(), re.M)
expected = re.findall(r"^#print axioms (\S+)$", Path("Axioms.lean").read_text(), re.M)
if sorted(expected) != sorted(name for name, _ in entries) or "HyperbolicCorners.theorem1" not in expected:
    raise SystemExit("Missing axiom report")
for name, axioms in entries:
    extra = set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"Unexpected axioms for {name}: {extra}")
print(f"Verified the three-axiom allowlist on {len(entries)} declarations.")
PY

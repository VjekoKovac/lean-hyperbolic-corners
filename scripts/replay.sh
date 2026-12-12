#!/usr/bin/env bash
# Independent export for con-ron, using the primitive roots of Lake 4.36.
# See Lake/CLI/Check.lean, builtinTargets, primitiveTargets and compareIt.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS=2
echo '$ lean --version'
lean --version
echo '$ lake --version'
lake --version
echo '$ lake build Solution'
lake build Solution
echo '$ tempdir="$(mktemp -d .lake/replay.XXXXXXXX)"'
tempdir="$(mktemp -d .lake/replay.XXXXXXXX)"
trap 'rm -rf "$tempdir"' EXIT
roots=(
  Quot Quot.mk Quot.lift Quot.ind HyperbolicCorners.theorem1
  propext Classical.choice Quot.sound
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
  Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
  semiOutParam outParam
)
printf '$ lake env leanexport Solution -- %s > "$tempdir/solution.ndjson"\n' "${roots[*]}"
lake env leanexport Solution -- "${roots[@]}" > "$tempdir/solution.ndjson"
echo '$ (cd "$tempdir" && sha256sum solution.ndjson)'
(cd "$tempdir" && sha256sum solution.ndjson)
echo '$ lake env con-ron --verified --jobs=2 "$tempdir/solution.ndjson"'
rc=0
lake env con-ron --verified --jobs=2 "$tempdir/solution.ndjson" || rc=$?
printf 'con-ron exit status = %s\n' "$rc"
exit "$rc"

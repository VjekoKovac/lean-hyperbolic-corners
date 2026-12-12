#!/usr/bin/env bash
# Fetch the transitive Mathlib cache for exactly the modules this checkout imports.
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(git ls-files -z '*.lean' | xargs -0 awk '/^(public )?import Mathlib\./ {print $NF}' | sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"

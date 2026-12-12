#!/usr/bin/env bash
# Run from a checkout with the dependencies and their compiled objects available.
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$(lean --print-prefix)/bin:$PATH"
exec lake comparator --config comparator.json

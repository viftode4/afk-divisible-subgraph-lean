#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean_path=$(lake env printenv LEAN_PATH)
lean_bin=$(lake env which lean)
cd bipartite
export LEAN_PATH="$lean_path:$PWD"
"$lean_bin" --version
python3 verify.py
for module in Core Padding AbsorbedCore AbsorbedWitness AbsorbedSmall; do
  "$lean_bin" -j2 -DautoImplicit=false -o "$module.olean" "$module.lean"
done
"$lean_bin" -j2 -DautoImplicit=false AbsorbedEdges.lean
python3 compare.py 6
python3 compare.py 1

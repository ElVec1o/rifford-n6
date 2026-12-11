#!/bin/bash
# Base job, after fetch_streams.sh U P1 P2a lists and building gen/: plan every statement, write the generated Lean
# modules (E/<NAME>/{G,P<g>,Asm}.lean and E/Final6.lean), pack the parts into jobs.  usage: plan.sh NJOBS LANES PBUDGET
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
NJ=${1:-120}; LANES=${2:-4}; PB=${3:-15000}
B=gen/target/release/n6gen; mkdir -p out/plans
python3 scripts/ci/stmts.py tsv streams > out/stmts.tsv
while IFS=$'\t' read -r name dir sexpr kind f; do
  $B streams/$dir plan=$ROOT/out/plans/$name pbudget=$PB | tail -1
  $B lean=$ROOT/lean stmt=$name plan=$ROOT/out/plans/$name "sexpr=$sexpr" datapfx=${DATAPFX:-..}/out/plans/$name
done < out/stmts.tsv
python3 scripts/ci/stmts.py final lean/LRSpectrumFull/RiffordN6C/E/Final6.lean
python3 scripts/ci/pack.py out "$NJ" "$LANES"

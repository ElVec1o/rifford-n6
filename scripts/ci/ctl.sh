#!/bin/bash
# Negative controls (final job, seat G). Regenerates the NPARTS smallest non-empty parts of statement U, mutates one
# token per category (ctl.py, seat F) and compiles out/ctl/Ctl.lean: every `n6_neg` is `chkSlice ... = false` by
# `Eq.refl false`, every `n6_pos` the untouched slice `= true`. The compile fails if the kernel accepts any corrupted slice.
# Needs: base oleans (Ck, AsmDefs, LoadE, E.U.G), gen binary, streams for U, lean/LRSpectrumFull/RiffordN6C/{Load,CtlLoad}.lean.
# usage: ctl.sh [NPARTS=6]   -> out/ctl/ctl.log ; prints CONTROLS PASS
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
NP=${1:-6}; B=$ROOT/gen/target/release/n6gen; C=$ROOT/out/ctl; mkdir -p "$C" out/logs
dir=$(awk -F'\t' '$1=="U"{print $2}' out/stmts.tsv)
# the NP smallest parts with at least 200 leaves (plan line: P g src off end pre leaves)
sel=$(awk '$1=="P" && $7>=200 {print $7, $2}' out/plans/U/plan.txt | sort -n | awk -v n="$NP" 'NR<=n {print $2}')
args=()
for g in $sel; do
  "$B" "streams/$dir" part="$ROOT/out/plans/U" parts="$g" > "out/logs/ctl-gen-$g.log" 2>&1 || { cat "out/logs/ctl-gen-$g.log"; exit 1; }
  mv "out/plans/U/p$g.bin" "$C/p$g.bin"; rm -f "out/plans/U/p$g.bin.txt"; args+=("$g:$C/p$g.bin")
done
python3 -I scripts/ci/ctlplan.py "$C" "$C/Ctl.lean" RiffordN6.E.U.S RiffordN6.E.U.G 7 1 "${args[@]}" | tee "$C/plan.txt"
want=$(awk -F= '/^controls=/{print $2}' "$C/plan.txt"); wpos=$(awk -F= '/^positives=/{print $2}' "$C/plan.txt")
# Load and CtlLoad are non-module helpers (not part of the proof); compile them if the base job did not
cd lean; OUT=.lake/build/lib/lean
if [ "${NOLAKE:-0}" = 1 ]; then LP=""; LEAN="$(elan which lean)"; else LP=":$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"; fi
for m in Load CtlLoad; do
  rel=LRSpectrumFull/RiffordN6C/$m
  [ -e "$OUT/$rel.olean" ] || LEAN_PATH="$PWD/$OUT$LP" "$LEAN" -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean" < /dev/null
done
LEAN_PATH="$PWD/$OUT$LP" "$LEAN" "$C/Ctl.lean" < /dev/null > "$C/ctl.log" 2>&1 || { cat "$C/ctl.log"; echo "CONTROLS FAIL (compile)"; exit 1; }
! grep -q "error" "$C/ctl.log" || { cat "$C/ctl.log"; echo "CONTROLS FAIL"; exit 1; }
neg=$(grep -c "NEG CtlG" "$C/ctl.log" || true); pos=$(grep -c "POS CtlG" "$C/ctl.log" || true)
cat "$C/ctl.log"
[ "$neg" = "$want" ] && [ "$pos" = "$wpos" ] || { echo "CONTROLS FAIL: $neg/$want negatives, $pos/$wpos positives logged"; exit 1; }
rm -f "$C"/*.bin
echo "CONTROLS PASS: $neg corrupted slices rejected by the kernel, $pos untouched slices accepted"

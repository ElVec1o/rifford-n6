#!/bin/bash
# One chunk job: LANES lanes in parallel; per part: regenerate its bundle from the tree stream with n6gen, kernel-check
# the module E/<stmt>/P<g> with `lean`, record a ledger line, delete the data (bundle file and private olean).
# usage: job.sh JOBID      -> out/ledger-chunk<JOBID>.tsv, out/oleans-chunk<JOBID>.tar
# ledger: stmt g module lean_sha256 bundle_sha256 olean_sha256 gen_secs lean_secs peak_kb run attempt
# Lake-free (seat G, 2026-12-11): the P<g> closure is Ck <- AsmDefs <- LoadE <- E.<S>.G (no Mathlib), so the chunk job
# runs the toolchain's `lean` with LEAN_PATH = our build dir only; no `lake exe cache get`, no Mathlib on the runner.
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
J=$1; JOB=out/jobs/job$J.txt; B=$ROOT/gen/target/release/n6gen
[ -s "$JOB" ] || { echo "no job file $JOB"; exit 1; }
mkdir -p out/logs; LEDGER=$ROOT/out/ledger-chunk$J.tsv; : > "$LEDGER"
LEAN="$(cd lean && elan which lean)"; OUT=.lake/build/lib/lean
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
# timed FILE cmd...: writes "secs peak_kb" (GNU time on Linux, BSD time on macOS for local tests)
timed() { local f=$1; shift
  if [ "$(uname)" = Darwin ]; then local r=0; /usr/bin/time -l "$@" 2> "$f.raw" || r=$?
    awk '/ real /{s=$1} /maximum resident set size/{k=int($1/1024)} END{print s, k}' "$f.raw" > "$f"; return $r
  else /usr/bin/time -f '%e %M' -o "$f" "$@"; fi; }
lane() {
  local ln=$1
  awk -F'\t' -v l="$ln" '$1==l' "$JOB" | while IFS=$'\t' read -r _ s g lv; do
    dir=$(awk -F'\t' -v s="$s" '$1==s{print $2}' out/stmts.tsv)
    [ -n "$dir" ] || { echo "statement $s not in out/stmts.tsv"; exit 1; }
    t0=$(date +%s)
    "$B" "streams/$dir" part="$ROOT/out/plans/$s" parts="$g" > "out/logs/gen-$s-$g.log" 2>&1 || { cat "out/logs/gen-$s-$g.log"; echo "GEN FAIL $s $g"; exit 1; }
    t1=$(date +%s)
    rel=LRSpectrumFull/RiffordN6C/E/$s/P$g; mkdir -p "lean/$OUT/${rel%/*}"
    test ! -e "lean/$OUT/$rel.olean" || { echo "already present: $rel"; exit 1; }
    if ! (cd lean && LEAN_PATH="$PWD/$OUT" timed "$ROOT/out/time-$ln.txt" \
          "$LEAN" -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean" < /dev/null > "$ROOT/out/logs/$s-P$g.log" 2>&1); then
      cat "out/logs/$s-P$g.log" "out/time-$ln.txt"; echo "BUILD FAIL $s P$g"; exit 1; fi
    ! grep -q "error" "out/logs/$s-P$g.log" || { cat "out/logs/$s-P$g.log"; echo "BUILD FAIL $s P$g"; exit 1; }
    test -s "lean/$OUT/$rel.olean" || { echo "no olean for $rel"; exit 1; }
    read -r secs kb < "out/time-$ln.txt"
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$s" "$g" "$rel" "$(sha lean/$rel.lean)" \
      "$(sha out/plans/$s/p$g.bin)" "$(sha lean/$OUT/$rel.olean)" \
      "$((t1-t0))" "$secs" "$kb" "${GITHUB_RUN_ID:-local}" "${GITHUB_RUN_ATTEMPT:-0}" >> "$LEDGER"
    rm -f "out/plans/$s/p$g.bin" "out/plans/$s/p$g.bin.txt" "lean/$OUT/$rel.olean.private"
    echo "lane $ln: $s P$g ok leaves=$lv gen=$((t1-t0))s lean=${secs}s peak=$((kb/1024))MB"
    for e in olean ilean olean.server ir; do if [ -e "lean/$OUT/$rel.$e" ]; then echo "lean/$OUT/$rel.$e"; fi; done >> "$ROOT/out/built-lane$ln.txt"
  done
}
pids=()
for ln in $(cut -f1 "$JOB" | sort -un); do : > out/built-lane$ln.txt; lane "$ln" & pids+=($!); done
st=0; for p in "${pids[@]}"; do wait "$p" || st=1; done
[ $st = 0 ] || { echo "CHUNK FAIL $J"; exit 1; }
[ "$(wc -l < "$LEDGER" | tr -d ' ')" = "$(wc -l < "$JOB" | tr -d ' ')" ] || { echo "ledger incomplete"; exit 1; }
cat out/built-lane*.txt > out/built-chunk$J.txt; tar -cf out/oleans-chunk$J.tar -T out/built-chunk$J.txt
echo "CHUNK PASS $J ($(wc -l < "$LEDGER" | tr -d ' ') parts, $(du -k out/oleans-chunk$J.tar | cut -f1) KB of oleans)"

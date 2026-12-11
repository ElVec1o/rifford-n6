#!/bin/bash
# Compile the listed modules one at a time with `lean`, in list order, and record each in a ledger (as in the N_5 CI).
# usage: build.sh LIST NAME   -> out/ledger-NAME.tsv and out/oleans-NAME.tar
# NOLAKE=1: use the toolchain's lean with LEAN_PATH = our build dir only (modules that need no Mathlib; local tests).
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
LIST="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; NAME="$2"
mkdir -p "$ROOT/out/logs"
LEDGER="$ROOT/out/ledger-$NAME.tsv"; : > "$LEDGER"
cd "$ROOT/lean"
OUT=.lake/build/lib/lean
if [ "${NOLAKE:-0}" = 1 ]; then LP=""; LEAN="$(elan which lean)"; else LP=":$(lake env printenv LEAN_PATH)"; LEAN="$(lake env which lean)"; fi
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1" | cut -d' ' -f1; else shasum -a 256 "$1" | cut -d' ' -f1; fi; }
timed() { local f=$1; shift
  if [ "$(uname)" = Darwin ]; then local r=0; /usr/bin/time -l "$@" 2> "$f.raw" || r=$?
    awk '/ real /{s=$1} /maximum resident set size/{k=int($1/1024)} END{print s, k}' "$f.raw" > "$f"; return $r
  else /usr/bin/time -f '%e %M' -o "$f" "$@"; fi; }
n=0; total=$(wc -l < "$LIST" | tr -d ' ')
: > "$ROOT/out/built-$NAME.txt"
while read -r M; do
  n=$((n+1)); rel=${M//.//}
  mkdir -p "$OUT/${rel%/*}"
  test ! -e "$OUT/$rel.olean" || { echo "already present before its compilation: $M"; exit 1; }
  if ! LEAN_PATH="$PWD/$OUT$LP" timed "$ROOT/out/time.txt" \
       "$LEAN" -R . -o "$OUT/$rel.olean" -i "$OUT/$rel.ilean" "$rel.lean" < /dev/null > "$ROOT/out/logs/$M.log" 2>&1; then
    cat "$ROOT/out/logs/$M.log" "$ROOT/out/time.txt"; echo "BUILD FAIL $M"; exit 1
  fi
  ! grep -q "error" "$ROOT/out/logs/$M.log" || { cat "$ROOT/out/logs/$M.log"; echo "BUILD FAIL $M"; exit 1; }
  read -r secs kb < "$ROOT/out/time.txt"
  echo "[$n/$total] $M ok wall=${secs}s peak=$((kb/1024))MB"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$M" "$(sha "$rel.lean")" \
    "$(sha "$OUT/$rel.olean")" "$secs" "$kb" "$NAME" "${GITHUB_RUN_ID:-local}" "${GITHUB_RUN_ATTEMPT:-0}" >> "$LEDGER"
  for e in olean ilean olean.server olean.private ir; do if [ -e "$OUT/$rel.$e" ]; then echo "lean/$OUT/$rel.$e"; fi; done >> "$ROOT/out/built-$NAME.txt"
done < "$LIST"
(cd "$ROOT" && tar -cf "out/oleans-$NAME.tar" -T "out/built-$NAME.txt")
echo "BUILD PASS $NAME"

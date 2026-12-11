#!/bin/bash
# Module lists.  usage: lists.sh base|asm  -> stdout, one module per line, dependency order
set -eo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"; cd "$ROOT"
P=LRSpectrumFull
case $1 in
base)
  for m in RiffordN6C.Ck RiffordN6C.AsmDefs RiffordN6C.LoadE CoveringAtInfinity CoveringEffective RiffordN5.Rules RiffordN5.Multi \
           RiffordN6.Cluster RiffordN6.Rules RiffordN6.Main RiffordN6.Final RiffordN6C.SoundA RiffordN6C.SoundB RiffordN6C.SoundC \
           RiffordN6C.SoundD RiffordN6C.SoundE RiffordN6C.SoundF RiffordN6C.AsmCover; do echo $P.$m; done
  cut -f1 out/stmts.tsv | while read -r s; do echo $P.RiffordN6C.E.$s.G; done ;;
asm)
  cut -f1 out/stmts.tsv | while read -r s; do echo $P.RiffordN6C.E.$s.Asm; done
  echo $P.RiffordN6C.E.Final6 ;;
esac

#!/bin/bash
# per statement S in $STMTS: run n6c9 (resumable; skipped if queue already finished), exact repair of residual items with n6r9 (originals kept .orig),
# full n6check6 (8 threads); next statement only on VERDICT PASS. Stops on bad cell (exact) / repair incomplete / checker non-pass / STOP / disk < 5 GB.
S0=/Users/vico/Documents/elvec1o/LRC/programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact; B=/Users/vico/Documents/elvec1o/LRC/programme/private/bin; C=$S0/cert
source $S0/stmts.sh
IL2=$(cat $S0/shrink/IL2.txt); IL4=$(tr ';' '\n' < $S0/shrink/IL2.txt | grep '^4' | tr '\n' ';' | sed 's/;$//')
for S in ${STMTS:-P1 P2a}; do
  R=$C/real9_$S
  free=$(df -g / | awk 'NR==2{print $4}'); [ "$free" -lt 5 ] && { echo "STOP disk ${free}G"; exit 3; }
  [ -f $R/STOP ] && { echo "STOP file in $S"; exit 6; }
  if [ $S = U ]; then M="il=$IL2"; CC=562949953421311; else M="il=$IL4"; CC=8796093022207; fi
  A="$(stmt_args $S | sed 's/il=[^ ]*//')"
  if [ -f $R.check ] && grep -q '^VERDICT PASS' $R.check; then echo "$S already PASS"; continue; fi
  echo "######## $S engine $(date +%T)"
  $B/n6c9 $A "$M" ccl=$CC out=$R thr=8 cert=1 2>&1 | tail -2 | cut -c1-300
  [ -f $R/STOP ] && { echo "STOP file in $S"; exit 6; }
  ids=$(awk '$1!="seed" && ($10>0||$11>0){print $1}' $R/done.log | tr '\n' ',')
  if [ -n "$ids" ]; then
    echo "######## $S repair $(date +%T): $ids"
    [ -f $R/done.log.orig ] || cp $R/done.log $R/done.log.orig
    for id in $(echo $ids | tr ',' ' '); do [ -f $R/pieces/$id.bin.orig ] || cp $R/pieces/$id.bin $R/pieces/$id.bin.orig; cp $R/pieces/$id.bin.orig $R/pieces/$id.bin; done
    $B/n6r9 $A "$M" ccl=$CC resfix=$ids dir=$R 2>$C/rep_$S.err > $C/rep_$S.out; cat $C/rep_$S.out | cut -c1-200
    nr=$(grep -c '^RESFIX' $C/rep_$S.out); ni=$(echo $ids | tr ',' '\n' | grep -c .)
    [ "$nr" = "$ni" ] || { echo "STOP repair incomplete in $S ($nr of $ni)"; exit 7; }
    grep -q 'badpts=[1-9]' $C/rep_$S.out && { echo "STOP exact bad point in $S (see rep_$S.err RESBAD)"; exit 8; }
    for id in $(echo $ids | tr ',' ' '); do mv $R/pieces/$id.bin.res $R/pieces/$id.bin; done
    awk 'NR==FNR{b[$2]=$12; h[$2]=$14; u[$2]=$15; sub("unres=","",u[$2]); next} {if(($1) in b){$10=0; $12=b[$1]; $14=h[$1]; $11=u[$1]} print}' $C/rep_$S.out $R/done.log.orig > $R/done.log.new
    [ $(wc -l < $R/done.log.new) -eq $(wc -l < $R/done.log.orig) ] || { echo "STOP done.log rewrite failed in $S"; exit 9; }
    mv $R/done.log.new $R/done.log
    left=$(awk '$10>0||$11>0' $R/done.log | wc -l); [ $left -eq 0 ] || { echo "STOP $left items still open in $S"; exit 5; }
  fi
  echo "######## $S checker $(date +%T)"
  $B/n6check6 $R table=$C/certified2.tab thr=8 refute=1 2>&1 | tail -6 | cut -c1-300 | tee $R.check
  grep -q '^VERDICT PASS' $R.check || { echo "STOP checker non-pass for $S"; exit 4; }
  echo "$S PASS $(date +%T)"
done
echo PIPE9DONE

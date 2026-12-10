#!/bin/bash
# production with n6c9 (Lemma CW kind 3 on, FABLE_SHRINK menu 2): U from the root, then P1, P2a; cert=1, 8 threads, resumable;
# full n6check6 (table certified2.tab) after each statement; stop on bad/unres, STOP file, disk < 5 GB, or checker non-PASS.
source /Users/vico/Documents/elvec1o/LRC/programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact/stmts.sh
B=/Users/vico/Documents/elvec1o/LRC/programme/private/bin; C=/Users/vico/Documents/elvec1o/LRC/programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact
IL2=$(cat $C/shrink/IL2.txt); IL4=$(tr ';' '\n' < $C/shrink/IL2.txt | grep '^4' | tr '\n' ';' | sed 's/;$//')
for S in ${STMTS:-U P1 P2a}; do
  free=$(df -g / | awk 'NR==2{print $4}'); if [ "$free" -lt 5 ]; then echo "STOP disk ${free}G"; exit 3; fi
  [ -f $C/cert/real9_$S/STOP ] && { echo "STOP file in $S"; exit 6; }
  if [ $S = U ]; then M="il=$IL2"; CC=562949953421311; else M="il=$IL4"; CC=8796093022207; fi
  echo "######## real9 $S $(date +%T) engine n6c9 ccl=$CC"
  $B/n6c9 $(stmt_args $S | sed 's/il=[^ ]*//') "$M" ccl=$CC out=$C/cert/real9_$S thr=8 cert=1 2>&1 | cut -c1-400
  [ -f $C/cert/real9_$S/STOP ] && { echo "STOP file (watcher) in $S"; exit 6; }
  if awk '$10>0||$11>0{f=1} END{exit !f}' $C/cert/real9_$S/done.log; then echo "STOP bad/unres/residual in $S"; exit 5; fi
  $B/n6check6 $C/cert/real9_$S table=$C/cert/certified2.tab thr=8 refute=1 2>&1 | tail -6 | cut -c1-300 | tee $C/cert/real9_$S.check
  grep -q '^VERDICT PASS' $C/cert/real9_$S.check || { echo "STOP checker non-pass for $S"; exit 4; }
done
echo RUNALL9DONE

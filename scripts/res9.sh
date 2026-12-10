#!/bin/bash
# repair the residual items of real9_U in place with n6c9 resfix (exact rnode; kind 3 known), originals kept as pieces/<id>.bin.orig and done.log.orig;
# then the full n6check6 on real9_U (8 threads); on PASS continue runall9 with P1 P2a.
S=/Users/vico/Documents/elvec1o/LRC/programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact; B=/Users/vico/Documents/elvec1o/LRC/programme/private/bin; C=$S/cert; R=$C/real9_U
source $S/stmts.sh; IL2=$(cat $S/shrink/IL2.txt)
[ -f $R/done.log.orig ] || cp $R/done.log $R/done.log.orig
ids=$(awk '$10>0||$11>0{print $1}' $R/done.log | tr '\n' ','); echo "repair: $ids"
for id in $(echo $ids | tr ',' ' '); do [ -f $R/pieces/$id.bin.orig ] || cp $R/pieces/$id.bin $R/pieces/$id.bin.orig; done
$B/n6r9 $(stmt_args U | sed 's/il=[^ ]*//') "il=$IL2" ccl=562949953421311 resfix=$ids dir=$R 2>$C/res9.err | tee $C/res9.out
nr=$(grep -c "^RESFIX" $C/res9.out); ni=$(echo $ids | tr ',' '\n' | grep -c .); [ "$nr" = "$ni" ] || { echo "RESFIX incomplete ($nr of $ni): pieces untouched"; exit 7; }
for id in $(echo $ids | tr ',' ' '); do mv $R/pieces/$id.bin.res $R/pieces/$id.bin; done
awk 'NR==FNR{b[$2]=$12; h[$2]=$14; u[$2]=$15; sub("unres=","",u[$2]); next} {if(($1) in b){$10=0; $12=b[$1]; $14=h[$1]; $11=u[$1]} print}' $C/res9.out $R/done.log.orig > $R/done.log
echo "items still with unres: $(awk '$11>0' $R/done.log | wc -l)"
echo "checker start $(date +%T)"
$B/n6check6 $R table=$C/certified2.tab thr=8 refute=1 2>&1 | tail -6 | cut -c1-300 | tee $C/real9_U.check
grep -q '^VERDICT PASS' $C/real9_U.check || { echo "STOP checker non-pass for U"; exit 4; }
echo "U PASS $(date +%T): $(grep '^VERDICT PASS' $C/real9_U.check)"
if lsof +D $C/real3_U >/dev/null 2>&1; then echo "real3_U has open files: not deleted"; else b=$(df -k / | awk 'NR==2{print $4}'); rm -rf $C/real3_U; a=$(df -k / | awk 'NR==2{print $4}'); echo "real3_U deleted, freed $(( (a-b)/1048576 )) GB"; fi
echo "continuing P1 P2a"
STMTS="P1 P2a" bash $S/runall9.sh

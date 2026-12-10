#!/bin/bash
# Gate 3: certify every list of menu 2 (shrink/IL2.txt) not yet in certified.tab: run St(f; l) with n6c9 (cert=1; kind 3 off), then n6check6;
# a list enters cert/certified2.tab only on VERDICT PASS. 5-lists use the certified 4-list menu M4 for ICW, as in lists.sh.
B=/Users/vico/Documents/elvec1o/LRC/programme/private/bin; C=/Users/vico/Documents/elvec1o/LRC/programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact/cert
S=/Users/vico/Documents/elvec1o/LRC/programme/private/INVENTION_2026_12/LP_CHAINS/n6_exact
O="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0 cert=1"
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"
TAB=$C/certified2.tab; cp $C/certified.tab $TAB; mkdir -p $C/lists9
tr ';' '\n' < $S/shrink/IL2.txt | while read L; do
  f=${L%%,*}; es=${L#*,}; line="L $f $(echo $es | tr ',' ' ')"
  grep -q "^$line [0-9a-f]*$" $C/certified.tab && { echo "have: $line"; continue; }
  id="LS_${f}_$(echo $es | tr ',' '_')"; d=$C/lists9/$id; rm -rf $d
  extra=""; [ "$f" = 5 ] && extra="il=$M4 icl=15"
  r=$(nice -n 15 $B/n6c9 n=$f D=8 wins=$es $O id=$id out=$d thr=1 $extra 2>&1 | grep -o 'COMPLETE nodes=[0-9]*\|TRUNCATED nodes=[0-9]*\|bad=[0-9]*\|unres=[0-9]*' | head -4 | tr '\n' ' ')
  v=$(nice -n 15 $B/n6check6 $d table=$C/certified.tab thr=1 2>&1 | grep -E 'VERDICT|^error|failures' | tr '\n' ' ' | cut -c1-400)
  h=$(echo "$v" | grep -o 'VERDICT PASS.*hash=[0-9a-f]*' | grep -o 'hash=[0-9a-f]*' | cut -d= -f2)
  if [ -n "$h" ]; then echo "$line $h" >> $TAB; echo "PASS $id $r $h"; else echo "FAIL $id $r :: $v"; fi
done
echo "table lines: $(wc -l < $TAB)"; echo LISTS9DONE

# statement definitions (FABLE_N6F 7.1); source this file.  Lists: ids 0..: see the il strings.
M4="4,1:0,2:0;4,1:0,3:0;4,2:0,3:0;4,1:0,2:0,3:0"
P5="5,1:0,2:0,3:0,5:0;5,1:0,2:0,4:0,5:0;5,2:0,3:0,4:0,5:0"
W3=1:0,2:0,3:0,4:0,5:-1,1:1,2:1,3:1,4:1,2:-1,3:-1,4:-1
W2=1:0,2:0,3:0,4:-1,7:0,8:0,1:1,2:1,3:1,6:1,7:1,5:3,5:4,2:-1,3:-1,7:-1,8:-1
WA=1:0,2:0,3:0,4:0,5:0,1:1,2:1,3:1,4:1,5:1
UW="zp=1 wins=0:1/8~7/8,0:9/8~15/8"
OPT="score=2 subs=0 wtry=8 pfix=1 pool=1 wtry2=8 kn=1 rmin=0"
stmt_args() { # id -> argument string
  case $1 in
    U)   echo "n=7 D=8 $UW w2max=47/7 il=$P5;$M4 icl=127 id=U $OPT";;
    P1)  echo "n=6 D=8 wins=$W3 w2max=89/9 il=$M4 icl=15 id=P1 $OPT";;
    P2a) echo "n=6 D=8 wins=$W2 w2max=89/9 il=$M4 icl=15 id=P2a $OPT";;
    P2b) echo "n=7 D=8 $UW w2max=79/7 w2min=9 xrow=0:-9:89:0:0:0:0 il=$P5;$M4 icl=127 id=P2b $OPT";;
  esac
}

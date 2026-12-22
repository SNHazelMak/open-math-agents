Read("P4_core.g");
tot:=[];;
for m in [3..7] do
  res:=P4Search(9,m,[1..NrSmallGroups(2^m)],true);
  Print("QMAX=9 m=",m," stats ",res[1]," survivors ",Length(res[2]),"\n");
od;
Print("DONE\n");
QUIT;

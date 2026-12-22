Read("P4_core.g");
res:=P4Search(9,8,[1..28046],true);
Print("QMAX=9 m=8 range [1..28046] stats ",res[1]," survivors ",Length(res[2]),"\n");
Print("DONE\n");
QUIT;


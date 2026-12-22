Read("P4_core.g");
res:=P4Search(9,8,[28047..56092],true);
Print("QMAX=9 m=8 range [28047..56092] stats ",res[1]," survivors ",Length(res[2]),"\n");
Print("DONE\n");
QUIT;


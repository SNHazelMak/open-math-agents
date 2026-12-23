SizeScreen([200, 8]);;
LoadPackage("autpgrp");;
Y := Image(IsomorphismPcGroup(SylowSubgroup(GL(4, 3), 2)));
t0 := NanosecondsSinceEpoch();
A := AutomorphismGroupPGroup(Y);
Print("type ", TNAM_OBJ(A), "\n");
if IsRecord(A) then Print("names ", RecNames(A), "\n"); fi;
Print("ms ", QuoInt(NanosecondsSinceEpoch() - t0, 10^6), "\n");
QUIT;

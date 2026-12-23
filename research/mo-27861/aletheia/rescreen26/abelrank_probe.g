for P in [SmallGroup(8,3),SmallGroup(8,4),SmallGroup(16,14),SmallGroup(32,50)] do
 Print(IdGroup(P)," AbelianRank=");
 if IsBoundGlobal("AbelianRank") then
  Print(ValueGlobal("AbelianRank")(P));
 fi;
 Print("\n");
od;
QUIT_GAP(0);

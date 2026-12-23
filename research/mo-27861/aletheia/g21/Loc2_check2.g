LoadPackage("autpgrp");;
LOC2_LIBRARY_MODE:=true;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Loc2_check1.g");;

p:=3;; r:=3;;
P:=ClassTwoPGroup(p,r);;
Print("P size=",Size(P),"=3^",41*r,
      " center=",Size(Centre(P)),
      " class=",NilpotencyClassOfGroup(P),"\n");
Print("START AUT P\n");;
A:=AutomorphismGroupPGroup(P);;
Print("AUT P size=",A.size,
      " factors=",Factors(A.size),
      " comparison=",A.size<Size(P),
      " pgroup?",ForAll(Factors(A.size),q->q=p),"\n");
Print("CHECK 2 END\n");
quit;

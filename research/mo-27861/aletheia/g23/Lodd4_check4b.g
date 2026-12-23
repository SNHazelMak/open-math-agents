Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_lib.g");
ScreenSelfTest();
SizeScreen([240,10000]);
# Check 4b: the five certificate-free groups of order 3^7 (check1): is Aut a 3-group?
for x in [[2187,131],[2187,144],[2187,145],[2187,146],[2187,158]] do
  P := SmallGroup(x[1], x[2]);
  D := Lodd4Data(P);
  A := AutomorphismGroup(P);
  Print("NOCERT ", x, " AutIsPGroup=", IsPGroup(A), " |Aut|=", Collected(Factors(Size(A))), " d=", D.d, " k=", D.k, " r=", D.r,
        " h=", D.h, " rhomin=", D.rhomin, " faithfulOnK=", D.faithful, " CP(K)=Phi:", Centralizer(P, D.R.K) = D.R.F,
        " class=", NilpotencyClassOfGroup(P), "\n");
od;
Print("COMPLETE\n");
QUIT_GAP(0);

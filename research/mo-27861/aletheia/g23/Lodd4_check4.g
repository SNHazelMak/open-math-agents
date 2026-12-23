Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g23/Lodd4_lib.g");
ScreenSelfTest();
SizeScreen([240,10000]);
# Check 4: the groups without certificate found by check1 (rho_min >= 1): is Aut a p-group,
# their invariants, and the p-ranks a(P), a(Aut P) (no drop expected; theorem allows drop <= r-h).
for x in [[729,56],[729,57],[2187,131],[2187,144],[2187,145],[2187,146],[2187,158]] do
  P := SmallGroup(x[1], x[2]);
  D := Lodd4Data(P);
  A := AutSucc(P);
  a := LogInt(Size(Lodd4MaxElAb(P)[1]), 3);
  aA := LogInt(Size(Lodd4MaxElAb(SylowSubgroup(A, 3))[1]), 3);
  Print("NOCERT ", x, " AutIsPGroup=", IsPGroup(A), " |Aut|=", Collected(Factors(Size(A))), " d=", D.d, " k=", D.k, " r=", D.r,
        " h=", D.h, " rhomin=", D.rhomin, " faithfulOnK=", D.faithful, " CP(K)=Phi:", Centralizer(P, D.R.K) = D.R.F,
        " class=", NilpotencyClassOfGroup(P), " a=", a, " a(Syl3 Aut)=", aA, "\n");
od;
Print("COMPLETE\n");
QUIT_GAP(0);

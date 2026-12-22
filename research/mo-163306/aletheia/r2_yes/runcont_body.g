SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
tot := rec(pairs := 0, thetas := 0, thetaTotal := 0, phis := 0, built := 0, thmB := 0, centralD := 0, invEq := 0, witness := 0, bigC := 0);;
capY := [];;
for i in AmIDS do
  st := AmSearchY(SmallGroup(128, i), 40, 40);
  for f in ["pairs", "thetas", "thetaTotal", "phis", "built", "thmB", "centralD", "invEq", "witness", "bigC"] do tot.(f) := tot.(f) + st.(f); od;
  if st.capped then Add(capY, i); fi;
  Print("AT ", i, " built=", st.built, " B=", st.thmB, " C=", st.centralD, " invEq=", st.invEq, " W=", st.witness, " capped=", st.capped, " bigC=", st.bigC, "\n");
od;
Print("DONE ", tot, " capY=", capY, "\n");
QUIT;

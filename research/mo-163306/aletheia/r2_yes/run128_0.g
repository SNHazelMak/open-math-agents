SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
tot := rec(Y := 0, pairs := 0, thetas := 0, thetaTotal := 0, phis := 0, built := 0, thmB := 0, centralD := 0, invEq := 0, witness := 0, bigC := 0);;
capY := [];;
for i in Filtered([1..NrSmallGroups(128)], j -> j mod 3 = 1) do
  st := AmSearchY(SmallGroup(128, i), 40, 40);
  tot.Y := i;
  for f in ["pairs", "thetas", "thetaTotal", "phis", "built", "thmB", "centralD", "invEq", "witness", "bigC"] do tot.(f) := tot.(f) + st.(f); od;
  if st.capped then Add(capY, i); fi;
  if st.built > 0 then Print("Y=", i, " built=", st.built, " B=", st.thmB, " C=", st.centralD, " invEq=", st.invEq, " W=", st.witness, " capped=", st.capped, "\n"); fi;
  if i mod 60 < 3 then Print("PROGRESS ", tot, " capY=", capY, "\n"); fi;
od;
Print("DONE ", tot, " capY=", capY, "\n");
QUIT;

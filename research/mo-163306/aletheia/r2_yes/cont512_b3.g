SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
Y := SmallGroup(128,1652);; Print("CHECK1652 abelian=", IsAbelian(Y), " lemma2pass=", Intersection(Set(List(AmC4Kernels(Y), IdGroup)), Set(List(AmV4Kernels(Y), IdGroup))) <> [], "\n");;
t0 := NanosecondsSinceEpoch();;
tot := rec(pairs := 0, thetas := 0, thetaTotal := 0, phis := 0, built := 0, thmB := 0, centralD := 0, invEq := 0, witness := 0, bigC := 0);;
capY := [];; skipped := 0;; lastDone := 0;;
for i in Filtered([1655..1990], j -> j mod 3 = 2) do
  if NanosecondsSinceEpoch() - t0 > 400 * 10^9 then break; fi;
  Y := SmallGroup(128, i);
  if not IsAbelian(Y) then
    ia := Set(List(AmC4Kernels(Y), IdGroup)); ib := Set(List(AmV4Kernels(Y), IdGroup));
    if Intersection(ia, ib) = [] then
      skipped := skipped + 1;
    else
      st := AmSearchY(Y, 40, 40);
      for f in ["pairs", "thetas", "thetaTotal", "phis", "built", "thmB", "centralD", "invEq", "witness", "bigC"] do tot.(f) := tot.(f) + st.(f); od;
      if st.capped then Add(capY, i); fi;
      Print("Y=", i, " built=", st.built, " B=", st.thmB, " C=", st.centralD, " invEq=", st.invEq, " W=", st.witness, " capped=", st.capped, " bigC=", st.bigC, "\n");
    fi;
  fi;
  lastDone := i;
od;
Print("STOP lastDone=", lastDone, " lemma2skipped=", skipped, " ", tot, " capY=", capY, "\n");
QUIT;


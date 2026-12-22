# Order-1024 amalgam search over Y = SmallGroup(256, i) for i in IDS (set before reading), resumable.
SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r3_yes/amalgam3.g");;
tStart := NanosecondsSinceEpoch();; lastDone := 0;;
for i in IDS do
  if NanosecondsSinceEpoch() - tStart > 450*10^9 then break; fi;
  Y := SmallGroup(256, i);
  AmT0 := NanosecondsSinceEpoch(); AmTmax := PERY*10^9;
  if IsBound(AmFirst) then Unbind(AmFirst); fi;
  st := AmSearchY(Y, MAXTH, MAXPHI);
  Print("Y=", i, " pairs=", st.pairs, " thTot=", st.thetaTotal, " built=", st.built, " B=", st.thmB, " C=", st.centralD,
        " d2=", st.rank2, " sep=", st.sep, " invEq=", st.invEq, " capped=", st.capped, " timeout=", st.timeout,
        " bigC=", st.bigC, " c1=", Set(st.c1), " secs=", Int((NanosecondsSinceEpoch()-AmT0)/10^9), "\n");
  if st.out <> [] then Print("CANDIDATE Y=", i, " count=", Length(st.out), "\n"); fi;
  lastDone := i;
od;
Print("STOP ", TAG, " lastDone=", lastDone, "\n");
QUIT;

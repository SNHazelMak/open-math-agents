SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
AmRecordIds := true;;
# (1) amalgam enumeration over all Y of order n/4
for n in [32, 64] do
  amP := []; amTot := rec(built := 0, thmB := 0, centralD := 0, invEq := 0, witness := 0, capped := false);
  for i in [1..NrSmallGroups(n/4)] do
    st := AmSearchY(SmallGroup(n/4, i), 10^6, 10^6);
    for f in ["built", "thmB", "centralD", "invEq", "witness"] do amTot.(f) := amTot.(f) + st.(f); od;
    if st.capped then amTot.capped := true; fi;
    if IsBound(st.ids) then Append(amP, List(st.ids, x -> x[1][2])); fi;
  od;
  amP := Set(amP);
  # (2) brute force: all P of order n with a Case-2 pair M ~ N
  bfP := [];
  for j in [1..NrSmallGroups(n)] do
    P := SmallGroup(n, j);
    if IsAbelian(P) then continue; fi;
    ab := AbelianInvariants(P);
    if Length(ab) < 3 or not ForAny(ab, x -> x mod 4 = 0) then continue; fi;
    Ms := EvKernelsToC4(P); tt := EvTriples(P);
    if ForAny(tt[2], tr -> ForAny(Ms, M -> not IsAbelian(M) and Size(ClosureGroup(M, tr[1])) = n and IdGroup(M) = IdGroup(tr[1]))) then
      Add(bfP, j);
    fi;
  od;
  # abelian P are excluded on the amalgam side too (Y abelian skipped), so compare nonabelian P only
  Print("n=", n, " amalgam: ", amTot, "\n   amP=", amP, "\n   bfP=", bfP, "\n   equal=", amP = bfP, "\n");
od;
QUIT;

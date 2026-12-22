SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");
names := ["size","ab","Zab","LCS","DS","exp","rank","Dab","Phiab","UCS","Om1","Ag1","CDab","classes"];
Diag := function(file)
  local P, Ms, tt, maxsub, tr, c2, invG, i, best, bestm, m, mN, invN, j, invMs;
  Read(file);
  P := Candidate(); if not IsPcGroup(P) then P := Image(IsomorphismPcGroup(P)); fi;
  Ms := EvKernelsToC4(P); invMs := List(Ms, EvInv);
  tt := EvTriples(P); maxsub := tt[1];
  best := -1;
  for tr in tt[2] do
    c2 := Filtered([1..Length(Ms)], j -> Size(ClosureGroup(Ms[j], tr[1])) = Size(P));
    if c2 = [] or IsAbelian(tr[1]) then continue; fi;
    if Size(DerivedSubgroup(tr[1])) = Size(DerivedSubgroup(P)) or Size(DerivedSubgroup(tr[1])) < 4 then continue; fi;
    invN := EvInv(tr[1]);
    mN := Maximum(List(c2, j -> EvMatch(invMs[j], invN)));
    invG := List(tr[2], i -> EvInv(maxsub[i]));
    m := (EvMatch(invG[1], invG[2]) + EvMatch(invG[1], invG[3]) + EvMatch(invG[2], invG[3])) / 3;
    if mN + m > best then best := mN + m; bestm := [mN, m, invG]; fi;
  od;
  Print(file, " MN=", Float(bestm[1]), " G=", Float(bestm[2]), "\n");
  for i in [1..Length(names)] do
    if not (bestm[3][1][i] = bestm[3][2][i] and bestm[3][2][i] = bestm[3][3][i]) then
      if i = 14 then Print("  differ: classes (class-size/order distribution)\n");
      else Print("  differ ", names[i], ": ", List(bestm[3], x -> x[i]), "\n"); fi;
    fi;
  od;
end;
Diag("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g10_B2.g");
Diag("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g10_A1.g");
Print("DIAGDONE\n");
QUIT;

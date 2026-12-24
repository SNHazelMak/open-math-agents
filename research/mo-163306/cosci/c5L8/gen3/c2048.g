SizeScreen([4000,24]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r1_yes/cand_equal_involutions_counterexample.g");
data := EqualInvolutionsData();
P := data[1]; N := data[3];
Gs := [];
for g in Elements(P) do
  if g in N then continue; fi;
  if ForAll(Gs, H -> not (g in H)) then Add(Gs, ClosureGroup(N, g)); fi;
  if Length(Gs) = 3 then break; fi;
od;
for G in Gs do
  A := Agemo(G, 2);
  Print("Cagemo ", Size(Centralizer(G, A)), " agemo ", Size(A), " Phi ", Size(FrattiniSubgroup(G)), "\n");
od;

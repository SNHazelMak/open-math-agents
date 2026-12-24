SizeScreen([4000,24]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r1_yes/cand_equal_involutions_counterexample.g");
data := EqualInvolutionsData();
P := data[1]; M := data[2]; N := data[3];
Print("sizes ", Size(P), " ", Size(M), " ", Size(N), "\n");
Print("MN ", Size(ClosureGroup(M, N)), " D ", Size(Intersection(M, N)), "\n");
Gs := [];
for g in GeneratorsOfGroup(P) do
  if not (g in N) then
    if ForAll(Gs, H -> not (g in H)) then Add(Gs, ClosureGroup(N, g)); fi;
  fi;
od;
# may not get all three from generators; scan a pc generating set of the quotient
if Length(Gs) < 3 then
  for g in Elements(P) do
    if g in N then continue; fi;
    if ForAll(Gs, H -> not (g in H)) then Add(Gs, ClosureGroup(N, g)); fi;
    if Length(Gs) = 3 then break; fi;
  od;
fi;
Print("nG ", Length(Gs), " sizes ", List(Gs, Size), "\n");
for G in Gs do
  Print("inv ", Number(Elements(G), x -> Order(x) <= 2),
        " agemo ", Size(Agemo(G, 2)),
        " class ", NilpotencyClassOfGroup(G),
        " Z ", Size(Centre(G)),
        " der ", Size(DerivedSubgroup(G)), "\n");
od;
Print("agemoM ", Size(Agemo(M, 2)), " agemoN ", Size(Agemo(N, 2)), "\n");

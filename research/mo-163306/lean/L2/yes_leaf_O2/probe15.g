SizeScreen([5000, 20]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O2/cand_1.g");
P := Candidate();
phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
V := Image(phi); pc := Pcgs(V); d := Length(pc);
funcs := Filtered(Tuples([0,1]*Z(2), d), v -> not IsZero(v));
maxsub := [];
for f in funcs do
  kb := NullspaceMat(TransposedMat([f]));
  K := Subgroup(V, List(kb, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
  Add(maxsub, PreImage(phi, K));
od;
for i1 in [1..Length(funcs)] do
  for i2 in [i1+1..Length(funcs)] do
    i3 := Position(funcs, funcs[i1]+funcs[i2]);
    if i3 = fail or i3 <= i2 then continue; fi;
    N := Intersection(maxsub[i1], maxsub[i2]);
    W := Omega(Centre(N), 2, 1);
    if Size(W) <> 64 then continue; fi;
    Print("N ab ", AbelianInvariants(N), " |W|=", Size(W), "\n");
    for idx in [i1,i2,i3] do
      g := First(GeneratorsOfGroup(maxsub[idx]), x -> not x in N);
      im := Subgroup(P, List(GeneratorsOfGroup(W), w -> Comm(w, g)));
      fix := Centralizer(W, g);
      Print("  |im|=", Size(im), " |fix|=", Size(fix), " |W:fix|=", Index(W, fix), "\n");
    od;
  od;
od;
QUIT;

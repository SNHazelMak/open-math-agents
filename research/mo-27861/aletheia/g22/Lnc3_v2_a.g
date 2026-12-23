Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g"); ScreenSelfTest();
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnc3_v2_lib.g");
N := SmallGroup(8,3); D := V2AutPerm(N);
Print("|Aut D8| brute=", Size(D.A), "\n");
for j in [7,8,9] do
  Q := SmallGroup(16,j); qg := MinimalGeneratingSet(Q);
  homs := Filtered(V2Homs(Q, qg, D.A), pr -> Size(Group(pr)) = 8);
  Print("Q=",j," surjection classes=",Length(homs),"\n");
  for pr in homs do
    c := V2Case(Q, qg, N, D, pr); P := c.P; e1 := Embedding(P,1); e2 := Embedding(P,2);
    # psi_q test
    Nl := List(AsList(N), n -> Image(e2,n)); Ql := AsList(Q);
    els := []; imgs := [];
    for n in Nl do for x in Ql do Add(els, n*Image(e1,x)); od; od;
    bad := [];
    for q in Ql do
      imgs := [];
      for n in Nl do for x in Ql do Add(imgs, n*Image(e1, q*x/q)); od; od;
      ok := true;
      for i in [1..Length(els)] do for k in [1..Length(els)] do
        if ok and imgs[Position(els, els[i]*els[k])] <> imgs[i]*imgs[k] then ok := false; fi;
      od; od;
      if not ok then Add(bad, q); fi;
    od;
    # check (8): psi_q hom iff alpha([q,x])=1 for all x
    pred := Filtered(Ql, q -> ForAll(Ql, x -> ForAll(Nl, n -> Image(e1,q*x/q/x)*n/Image(e1,q*x/q/x) = n)));
    Print("  id=", IdGroup(P), " R=", c.R, " |alpha(Q')|=", Size(Group(List(GeneratorsOfGroup(DerivedSubgroup(Q)), g->Image(e1,g)))) , " #bad q=", Length(bad), " (8)agree=", Set(Difference(Ql,bad)) = Set(pred), "\n");
  od;
od;
# sanity: V2CountR vs coset-stabiliser in AutomorphismGroup on a few binary/ternary cases
for spec in [[16,3,[16,7]],[16,14,[16,9]],[27,3,[81,8]],[27,5,[81,10]],[16,6,[16,8]]] do
  N := SmallGroup(spec[1],spec[2]); D := V2AutPerm(N); Q := SmallGroup(spec[3][1],spec[3][2]); qg := MinimalGeneratingSet(Q);
  homs := V2Homs(Q, qg, D.A);
  for pr in homs{[1..Minimum(4,Length(homs))]} do
    c := V2Case(Q,qg,N,D,pr); P := c.P; K := Image(Embedding(P,2));
    B := AutomorphismGroup(P); H := B;
    for x in GeneratorsOfGroup(P) do H := Stabilizer(H, AsSet(RightCoset(K,x)), OnSets); od;
    Print("sanity ", spec, " mine=", c.R, " stab=", Size(H), "\n");
  od;
od;
Print("V2A DONE\n"); QUIT_GAP(0);


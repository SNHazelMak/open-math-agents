Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Enumerate maps by testing the relations, independently for C_p and V.
Maps4 := function(Q, H)
  local gs, maps, ys, f;
  gs := SmallGeneratingSet(Q);
  maps := [];
  for ys in Tuples(Elements(H), Length(gs)) do
    f := GroupHomomorphismByImages(Q, H, gs, ys);
    if f <> fail then Add(maps, f); fi;
  od;
  return maps;
end;;

Admits4 := function(pi, E, p)
  return IsSubgroup(Kernel(pi), E) and IsAbelian(E)
    and ForAll(Elements(E), x -> x^p = One(E))
    and Image(pi, Centralizer(Source(pi), E)) = Range(pi);
end;;

# Stabilizing N is necessary for every pair, even before testing conjugation.
# No Delta or twist generators are used to obtain the successor.
Successor4 := function(pi)
  local P, Q, gs, B, iso, D, pair, qs, targets, T, count, a, images, i, rho;
  P := Source(pi); Q := Range(pi); gs := GeneratorsOfGroup(P);
  B := Stabilizer(AutomorphismGroup(P), Set(Elements(Kernel(pi))), OnSets);
  iso := IsomorphismPcGroup(B);
  D := DirectProduct(Q, Image(iso));
  pair := function(q, f)
    return Image(Embedding(D, 1), q) * Image(Embedding(D, 2), Image(iso, f));
  end;
  qs := Elements(Q);
  targets := List(qs, q -> List(gs, g -> Image(pi, g)^q));
  T := TrivialSubgroup(D); count := 0;
  for a in Elements(B) do
    images := List(gs, g -> Image(pi, Image(a, g)));
    for i in Positions(targets, images) do
      T := ClosureGroup(T, pair(qs[i], a));
      count := count + 1;
    od;
  od;
  rho := RestrictedMapping(Projection(D, 1), T);
  if Size(T) <> count or not IsSurjective(rho) then
    ScreenFail("successor enumeration");
  fi;
  return rec(rho := rho, pair := pair);
end;;

# A source isomorphism induces a base twist exactly when it matches kernels.
Returns4 := function(pi, rho)
  local iso;
  if Size(Source(pi)) <> Size(Source(rho)) then return false; fi;
  iso := IsomorphismGroups(Source(rho), Source(pi));
  if iso = fail then return false; fi;
  return RepresentativeAction(AutomorphismGroup(Source(pi)),
    Set(Elements(Image(iso, Kernel(rho)))), Set(Elements(Kernel(pi))),
    OnSets) <> fail;
end;;

Lap4 := function(label, pi, p, steps, control)
  local initial, Q, d, alpha, bound, pchain, j, P, N, V, seed, tests, E,
        succ, rho, T, gs, twists, u, f, S, delta, plus, exact, lower,
        carried, returns;
  initial := pi; Q := Range(pi);
  d := LogInt(Length(Maps4(Q, CyclicGroup(p))), p);
  alpha := First(GeneratorsOfGroup(AutomorphismGroup(Q)), a -> not IsOne(a));
  bound := p; pchain := true;
  for j in [1..steps] do
    P := Source(pi); N := Kernel(pi); gs := GeneratorsOfGroup(P);
    V := Subgroup(N, Filtered(Elements(Intersection(N, Center(P))),
                              x -> x^p = One(P)));
    if j = 1 then
      if (d < 2) <> (control = "rank-one") or
         (Size(V) = 1) <> (control = "no-center") then
        ScreenFail(Concatenation(label, ": wrong initial hypotheses"));
      fi;
      seed := V;
    fi;
    if not Admits4(pi, seed, p) then ScreenFail("lost seed"); fi;
    tests := [seed];
    if Size(N) <= 8 then
      for E in AllSubgroups(N) do
        if Admits4(pi, E, p) and E <> seed then Add(tests, E); fi;
      od;
    fi;
    succ := Successor4(pi); rho := succ.rho; T := Source(rho);
    twists := [];
    for u in Maps4(Q, V) do
      f := GroupHomomorphismByImages(P, P, gs,
               List(gs, x -> x * Image(u, Image(pi, x))));
      if f = fail or not IsBijective(f) then ScreenFail("bad twist"); fi;
      Add(twists, succ.pair(One(Q), f));
    od;
    S := Subgroup(T, twists);
    if Size(S) <> Size(V)^d or not IsSubgroup(Kernel(rho), S) then
      ScreenFail("twist subgroup");
    fi;
    Print(label, " step ", j, ": d=", d, " |V|=", Size(V), " |N|=",
          Size(N), " -> ", Size(Kernel(rho)), " tests=", Length(tests), "\n");
    for E in tests do
      delta := List(Elements(E), x -> succ.pair(Image(pi, x),
                                                InnerAutomorphism(P, x)));
      plus := Subgroup(T, Concatenation(delta, twists));
      exact := Size(E) * Size(V)^d / Size(Intersection(E, V));
      lower := Size(E) * Size(V)^(d-1);
      if not Admits4(rho, plus, p) or Size(plus) <> exact then
        ScreenFail(Concatenation(label, ": E+ admissibility or exact order"));
      fi;
      if Size(plus) < lower then
        ScreenFail(Concatenation(label, ": |E+|=", String(Size(plus)),
                    " < ", String(lower), " for |E|=", String(Size(E))));
      fi;
      if E = seed then carried := plus; fi;
    od;
    bound := bound * Size(V)^(d-1);
    if control <> "no-center" and Size(carried) < bound then
      ScreenFail("cumulative admissible order");
    fi;
    pchain := pchain and IsPGroup(P) and Size(P) mod p = 0 and Size(N) > 1;
    if pchain and Size(Kernel(rho)) < p^(1+j*(d-1)) then
      ScreenFail("p-group kernel bound");
    fi;
    pi := rho * alpha; seed := carried;
    returns := Returns4(initial, pi);
    if control = "main" and returns then ScreenFail("periodic cover"); fi;
    if control = "no-center" and not returns then ScreenFail("return control"); fi;
    if control = "rank-one" and Size(Kernel(pi)) <> Size(N) then
      ScreenFail("C8 control");
    fi;
  od;
end;;

Central4 := function(P)
  return NaturalHomomorphismByNormalSubgroup(P, Center(P));
end;;

# Third step transports a noncentral seed after V has vanished.
Lap4("D16->D8", Central4(SmallGroup(16,7)), 2, 3, "main");
Lap4("D8->V4", Central4(SmallGroup(8,3)), 2, 3, "main");
Lap4("D24->D12", Central4(SmallGroup(24,6)), 2, 2, "main");
Lap4("odd extraspecial", Central4(SmallGroup(27,3)), 3, 1, "main");
P4 := AbelianGroup([4,2,2]);;
Lap4("rank three", NaturalHomomorphismByNormalSubgroup(P4, FrattiniSubgroup(P4)),
     2, 1, "main");
# Noncentral admissible E with trivial and with proper nontrivial intersection.
Lap4("D8 x V4", Projection(DirectProduct(SmallGroup(8,3), SmallGroup(4,2)), 2),
     2, 1, "main");
Lap4("S3 x D8", Projection(DirectProduct(SmallGroup(6,1), SmallGroup(8,3)), 2),
     2, 1, "no-center");
P4 := CyclicGroup(8);;
Lap4("C8->C4", NaturalHomomorphismByNormalSubgroup(P4,
     Subgroup(P4, [GeneratorsOfGroup(P4)[1]^4])), 2, 1, "rank-one");
ScreenPass();

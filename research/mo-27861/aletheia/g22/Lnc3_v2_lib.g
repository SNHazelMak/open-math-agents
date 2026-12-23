# Verifier 2 for Lnc3: independent of AllHomomorphismClasses and of AutomorphismGroup(P).
# Aut(N) by brute force on generator images, as permutations of a fixed element list.
# Homs Q -> Aut N enumerated by hand (class reps x for first generator, C(x)-orbits on y).
# |R| counted as  sum over complements u_g = d_g e1(g)  of #{beta in Aut N : beta o gamma_g o beta^-1 = t_g}.

V2AutPerm := function(N)
  local El, ng, tups, auts, t, f;
  El := AsSSortedList(N);
  ng := MinimalGeneratingSet(N);
  auts := [];
  for t in Cartesian(List(ng, g -> El)) do
    f := GroupHomomorphismByImages(N, N, ng, t);
    if f <> fail and IsBijective(f) then
      Add(auts, PermList(List(El, e -> Position(El, Image(f, e)))));
    fi;
  od;
  return rec(El := El, ng := ng, perms := auts, A := Group(auts));
end;

V2PermToAut := function(N, D, p)
  return GroupHomomorphismByImagesNC(N, N, D.ng, List(D.ng, g -> D.El[Position(D.El, g)^p]));
end;

# all homs Q -> A (perm group), 2-generated Q, up to A-conjugacy; keep those with [x,y] <> 1
V2Homs := function(Q, qg, A)
  local fp, iso, rels, fg, res, cl, x, C, ys, orb;
  iso := IsomorphismFpGroupByGenerators(Q, qg);
  fp := Range(iso); rels := RelatorsOfFpGroup(fp); fg := FreeGeneratorsOfFpGroup(fp);
  res := [];
  for cl in ConjugacyClasses(A) do
    x := Representative(cl);
    C := Centralizer(A, x);
    ys := Filtered(AsList(A), y -> ForAll(rels, r -> IsOne(MappedWord(r, fg, [x, y]))));
    for orb in OrbitsDomain(C, ys, OnPoints) do
      if Comm(x, orb[1]) <> () then Add(res, [x, orb[1]]); fi;
    od;
  od;
  return res;
end;

# |R(P,pi)| for split P with embeddings e1:Q->P, e2:N->P
V2CountR := function(Q, qg, N, D, P, e1, e2)
  local A, Pel, conjperm, fp, iso, rels, fg, g1, g2, gam, stab, ta, tb, total, i, j, ua, ub;
  A := D.A;
  Pel := List(D.El, e -> Image(e2, e));
  conjperm := u -> PermList(List(Pel, m -> Position(Pel, u * m / u)));
  iso := IsomorphismFpGroupByGenerators(Q, qg);
  rels := RelatorsOfFpGroup(Range(iso)); fg := FreeGeneratorsOfFpGroup(Range(iso));
  g1 := Image(e1, qg[1]); g2 := Image(e1, qg[2]);
  gam := [conjperm(g1), conjperm(g2)];
  stab := Size(Stabilizer(A, gam, OnTuples));
  ta := List(Pel, d -> conjperm(d * g1));
  tb := List(Pel, d -> conjperm(d * g2));
  total := 0;
  for i in [1..Length(Pel)] do
    if RepresentativeAction(A, gam[1], ta[i], OnPoints) <> fail then
      ua := Pel[i] * g1;
      for j in [1..Length(Pel)] do
        ub := Pel[j] * g2;
        if ForAll(rels, r -> IsOne(MappedWord(r, fg, [ua, ub]))) then
          if RepresentativeAction(A, gam, [ta[i], tb[j]], OnTuples) <> fail then
            total := total + stab;
          fi;
        fi;
      od;
    fi;
  od;
  return total;
end;

V2Case := function(Q, qg, N, D, pair)
  local fa, fb, H, hom, P, e1, e2;
  fa := V2PermToAut(N, D, pair[1]); fb := V2PermToAut(N, D, pair[2]);
  H := Group(fa, fb);
  hom := GroupHomomorphismByImages(Q, H, qg, [fa, fb]);
  if hom = fail then Error("bad hom"); fi;
  P := SemidirectProduct(Q, hom, N);
  e1 := Embedding(P, 1); e2 := Embedding(P, 2);
  return rec(P := P, R := V2CountR(Q, qg, N, D, P, e1, e2));
end;

V2Scan := function(nord, nlist, qids)
  local tab, ni, N, D, qid, Q, qg, homs, pr, c, total;
  tab := []; total := 0;
  for ni in nlist do
    N := SmallGroup(nord, ni); D := V2AutPerm(N);
    if Size(D.A) <> Size(AutomorphismGroup(N)) or Length(D.perms) <> Size(D.A) then Error("aut mismatch"); fi;
    for qid in qids do
      Q := SmallGroup(qid[1], qid[2]); qg := MinimalGeneratingSet(Q);
      homs := V2Homs(Q, qg, D.A);
      for pr in homs do
        c := V2Case(Q, qg, N, D, pr);
        Add(tab, [qid, c.R / nord]); total := total + 1;
        if c.R <= nord then Print("NONINC ", [ni, qid, c.R], "\n"); fi;
      od;
    od;
    Print("N=", ni, " |Aut|=", Size(D.A), " cumulative=", total, "\n");
  od;
  Print("TOTAL ", total, " freq ", Collected(tab), "\n");
end;

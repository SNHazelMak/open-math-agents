# Lpg3 library: p-rank data and the explicit elementary abelian subgroup I*E' of Aut(P).
LPG3_DIR := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia";
Read(Concatenation(LPG3_DIR, "/screenlib.g"));
Read(Concatenation(LPG3_DIR, "/g22/Lpg3_ids.g"));

LogP := function(n, p) return LogInt(n, p); end;

# all conjugacy-class representatives of elementary abelian subgroups of maximal order
MaxElAb := function(G)
  local L, reps, m;
  L := LatticeByCyclicExtension(G, IsElementaryAbelian);
  reps := List(ConjugacyClassesSubgroups(L), Representative);
  m := Maximum(List(reps, Size));
  return Filtered(reps, H -> Size(H) = m);
end;

# returns record of invariants and the constructed group B = <I, E'>
Lpg3Data := function(G)
  local p, Phi, d, Z, S, r, W, s, Ms, a, M, ts, t, h2, Q, qp, Sb, gens, auts, j, k,
        f, imgs, inn, B, dimB, bound, cl;
  p := PrimePGroup(G);
  Phi := FrattiniSubgroup(G);
  d := LogP(Index(G, Phi), p);
  Z := Centre(G);
  S := Omega(Z, p, 1);
  r := LogP(Size(S), p);
  W := ClosureGroup(S, Phi);
  s := LogP(Index(W, Phi), p);
  Ms := MaxElAb(G);
  a := LogP(Size(Ms[1]), p);
  ts := List(Ms, M -> LogP(Index(ClosureGroup(M, Phi), Phi), p));
  t := Maximum(ts);
  M := Ms[Position(ts, t)];
  if not IsSubgroup(M, S) then Error("S not in M"); fi;
  # E' : x -> x f(xW), f in Hom(G/W, S)
  h2 := NaturalHomomorphismByNormalSubgroup(G, W);
  Q := Image(h2);
  qp := Pcgs(Q);
  Sb := MinimalGeneratingSet(S);
  if Length(Sb) <> r then Error("S basis"); fi;
  gens := GeneratorsOfGroup(G);
  auts := [];
  for j in [1 .. Length(qp)] do
    for k in [1 .. r] do
      imgs := List(gens, x -> x * Sb[k] ^ ExponentsOfPcElement(qp, Image(h2, x))[j]);
      f := GroupHomomorphismByImages(G, G, gens, imgs);
      if f = fail or not IsBijective(f) then Error("shift not automorphism"); fi;
      Add(auts, f);
    od;
  od;
  inn := List(MinimalGeneratingSet(M), m -> ConjugatorAutomorphism(G, m));
  B := Group(Concatenation(auts, inn, [IdentityMapping(G)]));
  if not IsElementaryAbelian(B) then Error("B not elementary abelian"); fi;
  dimB := LogP(Size(B), p);
  bound := Maximum(a + (t - s - 1) * r, (d - s) * r);
  cl := NilpotencyClassOfGroup(G);
  return rec(p := p, a := a, d := d, r := r, s := s, t := t, nM := Length(Ms),
             dimE := (d - s) * r, dimB := dimB, bound := bound, cl := cl,
             ok := dimB >= bound and dimB >= (d - s) * r and dimB >= a + (t - s - 1) * r
                   and (cl > 2 or a <= d + r),
             strict := (t >= s + 2) or ((d - s) * r > a),
             droplocus := (t <= s) and (a > (d - s) * r));
end;

# exact p-rank (for Aut, small cases)
PRankExact := function(H)
  return LogP(Size(MaxElAb(H)[1]), PrimePGroup(H));
end;

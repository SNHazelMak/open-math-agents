Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

HomDimension := function(Q, p)
  local Cp, homs, d, i;
  Cp := CyclicGroup(p);
  homs := AllHomomorphisms(Q, Cp);
  d := 0;
  for i in AbelianInvariants(Q) do
    if i mod p = 0 then
      d := d + 1;
    fi;
  od;
  if Length(homs) <> p^d then
    ScreenFail("HOMOMORPHISM COUNT");
  fi;
  return d;
end;

IsElementaryAbelianPrimeGroup := function(E, p)
  if IsTrivial(E) then
    return true;
  fi;
  return IsAbelian(E) and Exponent(E) = p;
end;

MaximumElementaryAbelian := function(S, K, cover, p)
  local best, E, C, reps;
  best := 1;
  reps := List(ConjugacyClassesSubgroups(K), Representative);
  for E in reps do
    if IsElementaryAbelianPrimeGroup(E, p) then
      C := Centralizer(S, E);
      if Size(Image(cover, C)) = Size(Range(cover)) then
        best := Maximum(best, Size(E));
      fi;
    fi;
  od;
  return best;
end;

Successor := function(P, cover)
  local Q, A, B, iso, D, eQ, eB, Qprojection, q, a, x, good,
        generators, T, nextCover;
  Q := Range(cover);
  A := AutomorphismGroup(P);
  B := AutSucc(P);
  iso := IsomorphismGroups(A, B);
  if iso = fail then
    ScreenFail("AUTOMORPHISM ISOMORPHISM");
  fi;
  D := DirectProduct(Q, B);
  eQ := Embedding(D, 1);
  eB := Embedding(D, 2);
  Qprojection := Projection(D, 1);
  generators := [];
  for q in Elements(Q) do
    for a in Elements(A) do
      good := true;
      for x in GeneratorsOfGroup(P) do
        if Image(cover, Image(a, x)) <>
           q * Image(cover, x) * Inverse(q) then
          good := false;
          break;
        fi;
      od;
      if good then
        Add(generators, Image(eQ, q) * Image(eB, Image(iso, a)));
      fi;
    od;
  od;
  if IsEmpty(generators) then
    ScreenFail("EMPTY SUCCESSOR");
  fi;
  T := Subgroup(D, generators);
  nextCover := RestrictedMapping(Qprojection, T);
  if Size(Image(nextCover, T)) <> Size(Q) then
    ScreenFail("SUCCESSOR NOT SURJECTIVE");
  fi;
  return rec(source := T, cover := nextCover);
end;

CheckCoverBound := function(P, N, p, exponentAdjustment)
  local cover, Q, V, d, m, successor, nextK, nextM, rhsExponent;
  cover := NaturalHomomorphismByNormalSubgroup(P, N);
  Q := Range(cover);
  V := Filtered(Elements(Intersection(N, Center(P))),
                v -> v^p = One(P));
  d := HomDimension(Q, p);
  m := MaximumElementaryAbelian(P, N, cover, p);
  successor := Successor(P, cover);
  nextK := Kernel(successor.cover);
  nextM := MaximumElementaryAbelian(successor.source, nextK,
                                    successor.cover, p);
  rhsExponent := d + exponentAdjustment;
  if Length(V) * nextM < Length(V)^rhsExponent * m then
    ScreenFail(Concatenation("BOUND ",
      String(SafeId(P)), " V=", String(Length(V)),
      " d=", String(d), " m=", String(m),
      " nextM=", String(nextM)));
  fi;
  return rec(quotient := Q, Vsize := Length(V), d := d,
             m := m, nextM := nextM, successor := successor);
end;

ScreenD8 := function()
  local P, N, r;
  P := SmallGroup(8, 3);
  N := Center(P);
  if IdGroup(FactorGroup(P, N)) <> [4, 2] then
    ScreenFail("D8 QUOTIENT");
  fi;
  r := CheckCoverBound(P, N, 2, 1);
  if [r.Vsize, r.d, r.m, r.nextM] <> [2, 2, 2, 4] then
    ScreenFail("D8 DATA");
  fi;
end;

ScreenQ8 := function()
  local P, N, r;
  P := SmallGroup(8, 4);
  N := Center(P);
  if IdGroup(FactorGroup(P, N)) <> [4, 2] then
    ScreenFail("Q8 QUOTIENT");
  fi;
  r := CheckCoverBound(P, N, 2, 1);
  if [r.Vsize, r.d, r.m, r.nextM] <> [2, 2, 2, 4] then
    ScreenFail("Q8 DATA");
  fi;
end;

ScreenPeriodicControls := function()
  local P, N, cover, r, Q, trivial;
  for P in [SmallGroup(4, 2), SmallGroup(8, 5),
            SmallGroup(8, 3)] do
    N := TrivialSubgroup(P);
    cover := NaturalHomomorphismByNormalSubgroup(P, N);
    Q := Range(cover);
    if HomDimension(Q, 2) < 1 then
      ScreenFail("PERIODIC QUOTIENT DIMENSION");
    fi;
    r := CheckCoverBound(P, N, 2, 1);
    if r.Vsize <> 1 or not IsTrivial(Kernel(r.successor.cover)) then
      ScreenFail("PERIODIC IDENTITY COVER");
    fi;
    if IsomorphismGroups(r.successor.source, P) = fail then
      ScreenFail("PERIODIC IDENTITY SUCCESSOR");
    fi;
  od;
end;

ScreenD8();
ScreenQ8();
ScreenPeriodicControls();
ScreenPass();

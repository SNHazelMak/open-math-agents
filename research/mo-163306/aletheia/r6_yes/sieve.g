# Round 6 YES: mod-3 sieve for the fixed-point group C = C_N(tau) of a 3-power cycling automorphism tau with
# tau(M) = M (Theorem 3 of draft_1.md).  For every 2-group C of the given order and every normal D0 with
# C/D0 = C4, test the necessary congruences
#   (H_ab)  |Hom(C_{2^a} x C_{2^b}, C)| = |Hom(C_{2^a} x C_{2^b}, D0)| mod 3  for all a, b >= 0 (b = 0: power counts),
#   (K)     |C| k(C) = |D0| k(D0) mod 3, i.e. k(C) = k(D0) mod 3   (Gamma = Z^2).
# Prints PASS lines and a summary per order.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

S6KernelsC4 := function(P)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o) if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
  res := []; seen := [];
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
      Add(res, PreImage(hab, Kernel(hom)));
    fi;
  od;
  return res;
end;;

# HomCounts(X, e): matrix h[a+1][b+1] = |Hom(C_{2^a} x C_{2^b}, X)|, 0 <= a, b <= e.
S6HomCounts := function(X, e)
  local els, h, a, b, x, cen;
  els := AsList(X);
  h := List([0..e], a -> List([0..e], b -> 0));
  for x in els do
    cen := AsList(Centralizer(X, x));
    for a in [0..e] do
      if x^(2^a) = One(X) then
        for b in [0..e] do
          h[a+1][b+1] := h[a+1][b+1] + Number(cen, y -> y^(2^b) = One(X));
        od;
      fi;
    od;
  od;
  return h;
end;;

S6Sieve := function(n, ids)
  local i, C, Ks, D0, e, hC, hD, okP, okH, okK, tot, passP, passAll, passAb, kC, kD, a;
  tot := 0; passP := 0; passAll := 0; passAb := 0;
  for i in ids do
    C := SmallGroup(n, i);
    if Length(AbelianInvariants(C)) = 0 then continue; fi;
    Ks := S6KernelsC4(C);
    if Ks = [] then continue; fi;
    e := Log(Exponent(C), 2);
    hC := fail; kC := fail;
    for D0 in Ks do
      tot := tot + 1;
      # power counts first (cheap, b = 0 column)
      okP := ForAll([1..e+1], a -> (Number(C, x -> x^(2^(a-1)) = One(C)) - Number(D0, x -> x^(2^(a-1)) = One(C))) mod 3 = 0);
      if not okP then continue; fi;
      passP := passP + 1;
      if IsAbelian(D0) then passAb := passAb + 1; Print("ABELIAN-PASS ", [n, i], " ", IdGroup(D0), "\n"); fi;
      if hC = fail then hC := S6HomCounts(C, e); kC := Length(ConjugacyClasses(C)); fi;
      hD := S6HomCounts(D0, e); kD := Length(ConjugacyClasses(D0));
      okH := ForAll([1..e+1], a -> ForAll([1..e+1], b -> (hC[a][b] - hD[a][b]) mod 3 = 0));
      okK := (kC - kD) mod 3 = 0;
      Print("POWPASS ", [n, i], " D0=", IdGroup(D0), " Hab=", okH, " k=", okK, " [kC,kD]=", [kC, kD], "\n");
      if okH and okK then passAll := passAll + 1; Print("PASS ", [n, i], " D0=", IdGroup(D0), "\n"); fi;
    od;
  od;
  Print("SUMMARY n=", n, " pairs=", tot, " powpass=", passP, " abelianpass=", passAb, " allpass=", passAll, "\n");
end;;

for n in [16, 32, 64] do S6Sieve(n, [1..NrSmallGroups(n)]); od;
S6Sieve(128, [1..NrSmallGroups(128)]);


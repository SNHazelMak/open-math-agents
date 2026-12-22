# Representative of the A4-symmetric family of draft_1.md, section 2:
# S = U x| H with H = SmallGroup(48,31) = C4 x A4 and U = SmallGroup(64,19); P = Sylow-2 subgroup of S (order 1024).
# The element of order 3 of H induces sigma in Aut(P) cycling G1,G2,G3 for every sigma-invariant N.
# Returns the first P (in AllHomomorphismClasses order) having a sigma-invariant N that passes |N'| < |P'|
# and N nonabelian, with 3 <= d(P) <= 5.
Candidate := function()
  local H, U, A, hom, S, P, c, X, Y, N, Pd;
  H := SmallGroup(48, 31);
  U := SmallGroup(64, 19);
  A := AutomorphismGroup(U);
  for hom in AllHomomorphismClasses(H, A) do
    S := Image(IsomorphismPcGroup(SemidirectProduct(H, hom, U)));
    P := SylowSubgroup(S, 2);
    if RankPGroup(P) < 3 or RankPGroup(P) > 5 then continue; fi;
    c := First(GeneratorsOfGroup(SylowSubgroup(S, 3)), x -> Order(x) = 3);
    Pd := Size(DerivedSubgroup(P));
    for X in MaximalSubgroupClassReps(P) do
      Y := X^c;
      if Y <> X then
        N := Intersection(X, Y);
        if IsSubset(X^(c^2), N) and not IsAbelian(N) and Size(DerivedSubgroup(N)) < Pd then
          return Image(IsomorphismPcGroup(P));
        fi;
      fi;
    od;
  od;
  return fail;
end;

LoadPackage("smallgrp");
SizeScreen([4000,24]);
Compare := function(a, b)
  local A, B, inv, f;
  A := SmallGroup(64, a);
  B := SmallGroup(64, b);
  inv := [
    ["id", IdSmallGroup(A), IdSmallGroup(B)],
    ["exp", Exponent(A), Exponent(B)],
    ["class", NilpotencyClassOfGroup(A), NilpotencyClassOfGroup(B)],
    ["d", RankPGroup(A), RankPGroup(B)],
    ["der", IdSmallGroup(DerivedSubgroup(A)), IdSmallGroup(DerivedSubgroup(B))],
    ["centre", Size(Centre(A)), Size(Centre(B))],
    ["inv", Number(Elements(A), x -> x^2 = x^0), Number(Elements(B), x -> x^2 = x^0)],
    ["ord4", Number(Elements(A), x -> Order(x) = 4), Number(Elements(B), x -> Order(x) = 4)],
    ["cc", Length(ConjugacyClasses(A)), Length(ConjugacyClasses(B))],
    ["norm", Length(NormalSubgroups(A)), Length(NormalSubgroups(B))],
    ["maxab", Collected(List(MaximalSubgroups(A), AbelianInvariants)), Collected(List(MaximalSubgroups(B), AbelianInvariants))],
    ["phi", Size(FrattiniSubgroup(A)), Size(FrattiniSubgroup(B))],
    ["ab", AbelianInvariants(A), AbelianInvariants(B)]
  ];
  for f in inv do Print(f, "\n"); od;
end;
Compare(90, 61);

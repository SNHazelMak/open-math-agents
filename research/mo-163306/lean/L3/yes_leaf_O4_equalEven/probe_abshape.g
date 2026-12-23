SizeScreen([4000, 24]);;
# Which abelianizations admit an index-4 C2^2-kernel isomorphic to an index-4 C4-kernel?
Shapes := [[4, 4, 4], [4, 4, 2, 2], [4, 4, 4, 2], [4, 4, 4, 4], [8, 4, 2, 2],
           [8, 4, 4, 2], [8, 8, 2, 2], [8, 4, 4, 4], [8, 8, 4, 2], [8, 8, 4, 4],
           [4, 4, 2, 2, 2], [8, 4, 2, 2, 2], [4, 4, 4, 2, 2], [8, 8, 2, 2, 2]];;
C4 := CyclicGroup(IsPcGroup, 4);;
V4 := AbelianGroup([2, 2]);;
for sh in Shapes do
  A := AbelianGroup(sh);
  subs := Filtered(MaximalSubgroupClassReps(A), H -> Index(A, H) = 2);
  # all index-4 subgroups: intersections of distinct maximals, plus cyclic kernels
  idx4 := [];
  maxs := MaximalSubgroups(A);
  for i in [1..Length(maxs)] do
    for j in [i+1..Length(maxs)] do
      H := Intersection(maxs[i], maxs[j]);
      if Index(A, H) = 4 then Add(idx4, H); fi;
    od;
  od;
  # also kernels of homs onto C4 that may not be intersections of maximals? 
  # index 4 always contains Phi if quotient is C2^2, but C4-kernels contain A^2 A' = Phi only if...
  # C4 quotient kernel has index 4 and may not contain Phi (Phi has index 2^d).
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  c := MinimalGeneratingSet(C4)[1];
  for t in Cartesian(List(ords, o -> [0..Minimum(3, o-1)])) do
    if ForAny(t, x -> x mod 2 = 1) then
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
      if Size(Image(hom)) = 4 then Add(idx4, Kernel(hom)); fi;
    fi;
  od;
  c4s := []; v4s := [];
  for H in idx4 do
    q := A/H;
    if AbelianInvariants(q) = [4] then Add(c4s, AbelianInvariants(H));
    elif AbelianInvariants(q) = [2, 2] then Add(v4s, AbelianInvariants(H)); fi;
  od;
  c4s := Set(c4s); v4s := Set(v4s);
  both := Intersection(c4s, v4s);
  Print(sh, " C4kernels ", c4s, " V4kernels ", v4s, " MATCH ", both, "\n");
od;
QUIT;

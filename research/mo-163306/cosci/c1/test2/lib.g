# Transfer tooling for cosci/c1/test2 (strategy H2: Artin transfer compatibility).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
OnlyFunctions := true;;
Read("evolve/evaluate.g");;

# Transfer G -> H/H' evaluated at x, via right transversal; returns element of Image(p), p : H -> H/H'.
TrEl := function(G, H, p, reps, x)
  return Product(reps, r -> Image(p, r*x/First(reps, s -> r*x/s in H)));
end;;

# [target type, image type, cokernel type] of the transfer G -> H^ab.
TrT := function(G, H)
  local reps, p, ig;
  reps := List(RightCosets(G, H), Representative);
  p := NaturalHomomorphismByNormalSubgroup(H, DerivedSubgroup(H));
  ig := Subgroup(Image(p), List(GeneratorsOfGroup(G), x -> TrEl(G, H, p, reps, x)));
  return [AbelianInvariants(H), AbelianInvariants(ig), AbelianInvariants(Image(p)/ig)];
end;;

# Intrinsic transfer multisets: index 2 (all maximal subgroups) and cyclic index 4 (all C4-kernels).
T2 := G -> Collected(List(MaximalSubgroups(G), h -> TrT(G, h)));;
T4 := G -> Collected(List(EvKernelsToC4(G), h -> TrT(G, h)));;

IdS := function(H) if Size(H) <= 256 then return IdGroup(H); fi; return [Size(H), AbelianInvariants(H)]; end;;
IsoS := function(A, B) return EvIso(A, B); end;;

# Mackey check: Tr_{P->M} restricted to G equals Tr_{G -> G meet M} followed by inclusion (G*M = P).
MackeyCheck := function(P, M, G)
  local H, pM, pH, rP, rG;
  H := Intersection(G, M);
  pM := NaturalHomomorphismByNormalSubgroup(M, DerivedSubgroup(M));
  pH := NaturalHomomorphismByNormalSubgroup(H, DerivedSubgroup(H));
  rP := List(RightCosets(P, M), Representative);
  rG := List(RightCosets(G, H), Representative);
  return ForAll(GeneratorsOfGroup(G), x ->
    Image(pM, PreImagesRepresentative(pH, TrEl(G, H, pH, rG, x))) = TrEl(P, M, pM, rP, x));
end;;

# All Case-2 markings [M, N, [G1,G2,G3]] of P with |M| = |N|, M*N = P (M a C4-kernel, N a C2^2-kernel).
Case2Marks := function(P)
  local Ms, tt, tr, M, res;
  res := [];
  Ms := EvKernelsToC4(P); tt := EvTriples(P);
  for tr in tt[2] do
    for M in Ms do
      if Size(ClosureGroup(M, tr[1])) = Size(P) then Add(res, [M, tr[1], tt[1]{tr[2]}]); fi;
    od;
  od;
  return res;
end;;

SizeScreen([4000,24]);;
# GL_d(2)-symmetric quotients: P = F_d / R with R Aut(F_d)-invariant.
# Then all C4-kernels are isomorphic, all C2^2-kernels containing Phi are isomorphic,
# all maximal subgroups are isomorphic; so P is a witness iff M ~ N.
d := 3;; cls := 3;;
F := FreeGroup(d);;
qs := PQuotient(F, 2, cls);;
epi := EpimorphismQuotientSystem(qs);;
Ph := Image(epi);;
Print("|F/lambda_", cls+1, "| = 2^", Log(Size(Ph),2), "\n");
lam := PCentralSeries(Ph, 2);;
Print("layer dims ", List([1..Length(lam)-1], i -> Log(Index(lam[i], lam[i+1]), 2)), "\n");
g := List(GeneratorsOfGroup(F), x -> Image(epi, x));;
# Nielsen generators of Aut(F_d) induced on Ph
auts := [];
Add(auts, GroupHomomorphismByImages(Ph, Ph, g, Concatenation(g{[2..d]}, [g[1]])));
Add(auts, GroupHomomorphismByImages(Ph, Ph, g, Concatenation([g[2], g[1]], g{[3..d]})));
Add(auts, GroupHomomorphismByImages(Ph, Ph, g, Concatenation([g[1]^-1], g{[2..d]})));
Add(auts, GroupHomomorphismByImages(Ph, Ph, g, Concatenation([g[1]*g[2]], g{[2..d]})));
Print("auts ok: ", List(auts, IsBijective), "\n");
L := lam[Length(lam)-1];;  # last nontrivial layer (elementary abelian, central)
pcgs := Pcgs(L);;
iso := IsomorphismPcGroup(L);;
mats := List(auts, a -> List(pcgs, x -> ExponentsOfPcElement(pcgs, Image(a, x)) * Z(2)));;
gm := GModuleByMats(mats, GF(2));;
subs := MTX.BasesSubmodules(gm);;
Print("dim last layer ", Length(pcgs), " #submodules ", Length(subs), " dims ", List(subs, Length), "\n");
SymTest := function(P, g)
  local hom, Phi, M, N, K, Gs, inv;
  Phi := FrattiniSubgroup(P);
  # M: kernel of x1 -> 1 in C4, others -> 0
  hom := GroupHomomorphismByImages(P, CyclicGroup(IsPermGroup, 4), g, Concatenation([(1,2,3,4)], List([2..d], i -> ())));
  if hom = fail then return "noC4"; fi;
  M := Kernel(hom);
  N := ClosureGroup(Phi, Concatenation([g[1]], g{[4..d]}));
  if Index(P, N) <> 4 then return "badN"; fi;
  Gs := Filtered(MaximalSubgroups(P), U -> IsSubset(U, N));
  inv := X -> [AbelianInvariants(X), Size(DerivedSubgroup(X)), Size(Center(X)), NilpotencyClassOfGroup(X), RankPGroup(X) ];
  return [Size(P), "MN:", inv(M) = inv(N), inv(M), inv(N), "G:", List(Gs, U -> AbelianInvariants(U))];
end;;
for S in subs do
  if Length(S) < Length(pcgs) then
    Sg := SubgroupNC(Ph, List(S, v -> PcElementByExponents(pcgs, List(v, IntFFE))));
    nat := NaturalHomomorphismByNormalSubgroup(Ph, Sg);
    P := Image(nat);
    Print("codim ", Length(pcgs) - Length(S), ": ", SymTest(P, List(g, x -> Image(nat, x))), "\n");
  fi;
od;
QUIT;

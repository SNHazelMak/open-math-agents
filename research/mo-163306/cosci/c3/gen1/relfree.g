SizeScreen([4000,24]);
LoadPackage("nq");
# Relatively free 2-groups of rank 3: Aut induces GL(3,Z/2^e) on P^ab, so all G_v are isomorphic.
# One RFTest per group: M0 = ker(x1->1, x2,x3->0 into C4), N0 = <x1>Phi(P).
Inv := function(X)
  return [Size(X), AbelianInvariants(X), NilpotencyClassOfGroup(X), Size(Centre(X)),
          AbelianInvariants(Centre(X)), Size(DerivedSubgroup(X)), AbelianInvariants(DerivedSubgroup(X)),
          MyRank(FQ(X)) ];
end;
FQ := X -> X/FrattiniSubgroup(X);
MyRank := X -> Length(AbelianInvariants(X));
RFTest := function(name, P)
  local g, Phi, hom, A, imgs, M0, N0, eps, gens, i;
  P := Image(IsomorphismPcGroup(P));
  gens := Pcgs(P){[1..RankPGroup(P)]};
  Print(name, " |P|=2^", Log(Size(P),2), " d=", Length(gens), " class=", NilpotencyClassOfGroup(P), " exp=", Exponent(P), "\n");
  if Length(gens) <> 3 then Print("  skip d<>3\n"); return; fi;
  Phi := FrattiniSubgroup(P);
  # use the pc generators corresponding to the free generators
  gens := Pcgs(P){[1..3]};
  if Size(Subgroup(P,gens)) <> Size(P) then Print("  gens not generating\n"); return; fi;
  M0 := ClosureGroup(DerivedSubgroup(P), [gens[2],gens[3],gens[1]^4]); Print("  P/M0 cyclic:", IsCyclic(P/M0), "\n");
  N0 := ClosureGroup(Phi, gens[1]);
  Print("  index M0=", Index(P,M0), " N0=", Index(P,N0), " M0N0=P:", Size(ClosureGroup(M0,N0))=Size(P), "\n");
  Print("  M0 ", Inv(M0), "\n  N0 ", Inv(N0), "\n");
  Print("  |P'|=", Size(DerivedSubgroup(P)), "\n");
end;
F := FreeGroup("a","b","c","x");
# exponent-4 class 3 and 4, rank 3
for c in [2,3] do
  G := F/[F.4^4];
  RFTest(Concatenation("B(3,4)/gamma", String(c+1)), NilpotentQuotient(G, [F.4], c));
od;
F3 := FreeGroup(3);
for c in [2,3] do
  RFTest(Concatenation("F3/lambda", String(c+1)), Image(EpimorphismQuotientSystem(PQuotient(F3, 2, c))));
od;
QUIT;


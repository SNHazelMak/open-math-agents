SizeScreen([8000, 24]);
LoadPackage("smallgrp");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r10_yes/cand_s8.g");
P := Candidate();
Print("loaded |P|=", Size(P), " d=", Length(AbelianInvariants(P)), " ab=", AbelianInvariants(P),
      " cls=", NilpotencyClassOfGroup(P), " exp=", Exponent(P), "\n");

# reproduce evaluator kernels
hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
A := Image(hab);
gens := IndependentGeneratorsOfAbelianGroup(A);
ords := List(gens, Order);
C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
tuples := Cartesian(List(ords, function(o) if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
Ms := []; seen := [];
for t in tuples do
  if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
    Add(seen, List(t, x -> (4 - x) mod 4));
    hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
    Add(Ms, PreImage(hab, Kernel(hom)));
  fi;
od;
phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
V := Image(phi); pc := Pcgs(V); d := Length(pc);
funcs := Filtered(Tuples([0,1]*Z(2), d), v -> not IsZero(v));
maxsub := [];
for f in funcs do
  kerbasis := NullspaceMat(TransposedMat([f]));
  K := Subgroup(V, List(kerbasis, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
  Add(maxsub, PreImage(phi, K));
od;
# find best Case2 N by ab-product closeness
best := 0; bestRec := fail;
for i1 in [1..Length(funcs)] do
  for i2 in [i1+1..Length(funcs)] do
    i3 := Position(funcs, funcs[i1]+funcs[i2]);
    if i3 = fail or i3 <= i2 then continue; fi;
    N := Intersection(maxsub[i1], maxsub[i2]);
    for j in [1..Length(Ms)] do
      if Size(ClosureGroup(Ms[j], N)) <> Size(P) then continue; fi;
      ma := AbelianInvariants(Ms[j]); na := AbelianInvariants(N);
      sc := Number([1..Maximum(Length(ma),Length(na))], k ->
        IsBound(ma[k]) and IsBound(na[k]) and ma[k]=na[k]);
      if sc > best then
        best := sc;
        bestRec := rec(M := Ms[j], N := N, G := [maxsub[i1], maxsub[i2], maxsub[i3]],
                       ma := ma, na := na);
      fi;
    od;
  od;
od;
M := bestRec.M; N := bestRec.N;
Print("best partial ab-agree ", best, " Mab=", bestRec.ma, " Nab=", bestRec.na, "\n");
Print("|M'|=", Size(DerivedSubgroup(M)), " |N'|=", Size(DerivedSubgroup(N)),
      " |P'|=", Size(DerivedSubgroup(P)), "\n");
Print("dM=", Length(bestRec.ma), " dN=", Length(bestRec.na),
      " |M/PhiM|=", Index(M, FrattiniSubgroup(M)),
      " |N/PhiN|=", Index(N, FrattiniSubgroup(N)), "\n");
Print("|Z(M)|=", Size(Centre(M)), " |Z(N)|=", Size(Centre(N)),
      " |Z(P)|=", Size(Centre(P)), "\n");
Print("expM=", Exponent(M), " expN=", Exponent(N), "\n");
Print("lcsM=", List(LowerCentralSeries(M), Size), "\n");
Print("lcsN=", List(LowerCentralSeries(N), Size), "\n");
D := Intersection(M, N);
Print("|D|=", Size(D), " |PhiM|=", Size(FrattiniSubgroup(M)),
      " |D cap PhiN|=", Size(Intersection(D, FrattiniSubgroup(N))), "\n");
# G invariants
for i in [1..3] do
  G := bestRec.G[i];
  Print("G", i, " ab=", AbelianInvariants(G), " |G'|=", Size(DerivedSubgroup(G)),
        " exp=", Exponent(G), " |Z|=", Size(Centre(G)), "\n");
od;
# centre of P: can a central quotient close the rank gap?
ZP := Centre(P);
Print("|ZP|=", Size(ZP), " ZPab=", AbelianInvariants(ZP), " |Omega|=", Size(Omega(ZP,2,1)), "\n");
# sigma? look for an order-3 auto is too expensive. Try quotients by subgroups of Omega(Z) of order 2
# that lie in M and N (so both survive) and compare new ab.
OZ := Omega(Z, 2, 1);
Print("trying central quotients, |OZ|=", Size(OZ), "\n");
ntry := 0;
for z in Elements(OZ) do
  if z = One(P) then continue; fi;
  if not (z in M and z in N) then continue; fi;
  ntry := ntry + 1;
  if ntry > 30 then break; fi;
  Q := P / Subgroup(P, [z]);
  # too crude: Subgroup may not be normal — it is, z central.
od;
Print("central involutions in D: ", Number(Elements(OZ), z -> z <> One(P) and z in D), "\n");
# quotient by whole Omega(Z) cap D and by a random few normal closures already central
hom := NaturalHomomorphismByNormalSubgroup(P, Subgroup(P, Filtered(Elements(OZ), z -> z in D)));
Q := Image(hom);
Print("quotient by OZ cap D: |Q|=", Size(Q), "\n");
QUIT;

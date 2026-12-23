# Probe 12: does the O3-shaped N of order 2048 have an exotic V4-kernel?
S := ElementaryAbelianGroup(IsPcGroup, 128);
sp := Pcgs(S);
e1 := sp[1]; e2 := sp[2]; f1 := sp[3]; f2 := sp[4]; rho := sp[5]; z := sp[6]; r3 := sp[7];
aT := GroupHomomorphismByImages(S, S, sp, [e1*e2, e2*rho, f1, f2, rho, z, r3]);
aV := GroupHomomorphismByImages(S, S, sp, [e1, e2, f1*z, f2, rho, z, r3]);
aW := GroupHomomorphismByImages(S, S, sp, [e1, e2, f1, f2*z, rho, z, r3]);
A := Group(aT, aV, aW);
Q := AbelianGroup(IsPcGroup, [4, 2, 2]);
gens := MinimalGeneratingSet(Q);
imgs := []; usedV := false;
for g in gens do
  if Order(g) = 4 then Add(imgs, aT);
  elif not usedV then Add(imgs, aV); usedV := true;
  else Add(imgs, aW); fi;
od;
phi := GroupHomomorphismByImages(Q, A, gens, imgs);
P0 := SemidirectProduct(Q, phi, S);
# N = preimage of <t>
embQ := Embedding(P0, 1); embS := Embedding(P0, 2);
t := Image(embQ, First(gens, g -> Order(g) = 4));
Sbar := Image(embS, S);
N := ClosureGroup(Sbar, t);
Print("|N|=", Size(N), " ab ", AbelianInvariants(N), "\n");
# C4-kernel D = Sbar, order 128 in this abelian-D model. Too small and abelian.
# Instead report whether N has both kernel types of equal order and equal cheap invariants.
C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
V4 := ElementaryAbelianGroup(IsPcGroup, 4); vv := MinimalGeneratingSet(V4);
# homomorphisms from N onto C4 and onto V4 via abelianization
hab := NaturalHomomorphismByNormalSubgroup(N, DerivedSubgroup(N));
Aab := Image(hab);
igens := IndependentGeneratorsOfAbelianGroup(Aab);
ords := List(igens, Order);
Print("Nab gens ", ords, "\n");
# one C4 kernel and a few V4 kernels, compare cheap invariants of kernels of equal order
tuples := Cartesian(List(ords, function(o) if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end));
nC4 := 0; nV := 0; hit := 0;
# V4 kernels from Frattini
phiF := NaturalHomomorphismByNormalSubgroup(N, FrattiniSubgroup(N));
VF := Image(phiF);
Print("dN ", RankPGroup(N), " |Phi| ", Size(FrattiniSubgroup(N)), "\n");
# sample: kernels of homs N -> C4
seen := [];
for tup in tuples do
  if not ForAny(tup, x -> x mod 2 = 1) then continue; fi;
  if tup in seen then continue; fi;
  Add(seen, List(tup, x -> (4 - x) mod 4));
  hom := GroupHomomorphismByImages(Aab, C4, igens, List(tup, x -> c^x));
  if hom = fail or Size(Image(hom)) <> 4 then continue; fi;
  K := PreImage(hab, Kernel(hom));
  nC4 := nC4 + 1;
  if nC4 > 6 then break; fi;
  Print("C4ker |K|=", Size(K), " ab ", AbelianInvariants(K), " |Z| ", Size(Centre(K)),
        " |K'| ", Size(DerivedSubgroup(K)), " cl ", NilpotencyClassOfGroup(K), "\n");
od;
Print("nC4sampled ", nC4, "\n");
Print("DONE12\n");
QUIT;

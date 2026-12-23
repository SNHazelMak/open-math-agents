SizeScreen([2000, 12]);;
LoadPackage("autpgrp");;
N := Image(IsomorphismPcGroup(SylowSubgroup(GL(4, 3), 2)));
A := AutomorphismGroupPGroup(N);
AG := A.group;
Print("|N|=", Size(N), " |Aut|=", Size(AG), " d=", RankPGroup(N),
      " cl=", NilpotencyClassOfGroup(N), " |N'|=", Size(DerivedSubgroup(N)), "\n");
# C4-kernels via abelianization
hab := NaturalHomomorphismByNormalSubgroup(N, DerivedSubgroup(N));
Ab := Image(hab);
gens := IndependentGeneratorsOfAbelianGroup(Ab);
ords := List(gens, Order);
C4 := CyclicGroup(IsPcGroup, 4); c4 := MinimalGeneratingSet(C4)[1];
tuples := Cartesian(List(ords, function(o) if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
Das := [];
for t in tuples do
  if ForAny(t, x -> x mod 2 = 1) then
    hom := GroupHomomorphismByImagesNC(Ab, C4, gens, List(t, x -> c4^x));
    Add(Das, PreImage(hab, Kernel(hom)));
  fi;
od;
Print("C4-kernels ", Length(Das), "\n");
if Length(Das) = 0 then Print("no C4 kernel\n"); QUIT; fi;
D := Das[1];
Print("|D|=", Size(D), " N/D ", AbelianInvariants(N/D), "\n");
# involutions among a short random list that preserve D
elts := [One(AG)];
gensA := GeneratorsOfGroup(AG);
for i in [1..40] do
  Add(elts, Random(AG));
od;
inv := Filtered(elts, a -> Order(a) = 2 and Image(a, D) = D);
Print("sample involutions preserving D: ", Length(inv), "\n");
# also squares of random elements, and commutators of generators, as involution sources
for g in gensA do
  if Order(g) mod 2 = 0 then
    a := g^(Order(g)/2);
    if Order(a) = 2 and Image(a, D) = D then Add(inv, a); fi;
  fi;
od;
Print("after gen-squares ", Length(inv), "\n");
InvG := function(G)
  return [AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          Exponent(G), NilpotencyClassOfGroup(G), RankPGroup(G)];
end;
tried := 0; shown := 0;
for i in [1..Length(inv)] do
  for j in [i+1..Length(inv)] do
    if inv[i] * inv[j] <> inv[j] * inv[i] then continue; fi;
    if Order(inv[i] * inv[j]) <> 2 then continue; fi;
    tried := tried + 1;
    V := ElementaryAbelianGroup(4);
    phi := GroupHomomorphismByImages(V, AG, GeneratorsOfGroup(V), [inv[i], inv[j]]);
    if phi = fail then continue; fi;
    V := Source(phi);
    P := SemidirectProduct(V, phi, N);
    # M = D rtimes V. Embeddings: SemidirectProduct(V, phi, N) embeds V as 1, N as 2.
    eV := Embedding(P, 1); eN := Embedding(P, 2);
    NP := Image(eN);
    MP := ClosureGroup(Image(eN, D), Image(eV));
    if Size(MP) <> Size(N) then continue; fi;
    im := InvG(MP); inn := InvG(NP);
    shown := shown + 1;
    if shown <= 8 or im = inn then
      Print("pair ", i, ",", j, " eq=", im = inn, " |P|=", Size(P),
            " PQ=", AbelianInvariants(P/MP), "/", AbelianInvariants(P/NP), "\n");
      Print("  M ", im, "\n  N ", inn, "\n");
    fi;
    if im = inn then Print("HIT\n"); break; fi;
  od;
od;
Print("commuting pairs tried ", tried, "\nSYLOW done\n");
QUIT;

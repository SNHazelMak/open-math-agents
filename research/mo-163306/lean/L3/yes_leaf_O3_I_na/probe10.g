# Probe 10: working constructors, then an order-8192 O3-shaped group.
S := ElementaryAbelianGroup(IsPcGroup, 128);
sp := Pcgs(S);
e1 := sp[1]; e2 := sp[2]; f1 := sp[3]; f2 := sp[4]; rho := sp[5]; z := sp[6]; r3 := sp[7];
aT := GroupHomomorphismByImages(S, S, sp, [e1*e2, e2*rho, f1, f2, rho, z, r3]);
aV := GroupHomomorphismByImages(S, S, sp, [e1, e2, f1*z, f2, rho, z, r3]);
aW := GroupHomomorphismByImages(S, S, sp, [e1, e2, f1, f2*z, rho, z, r3]);
A := Group(aT, aV, aW);
Q := AbelianGroup(IsPcGroup, [4, 2, 2]);
gens := MinimalGeneratingSet(Q);
Print("ords ", List(gens, Order), "\n");
imgs := [];
for g in gens do
  if Order(g) = 4 then Add(imgs, aT);
  elif Length(Filtered(imgs, x -> x = aV)) = 0 then Add(imgs, aV);
  else Add(imgs, aW); fi;
od;
# the above matching is order-based and may assign both order-2 gens correctly if we track count
imgs := [];
usedV := false;
for g in gens do
  if Order(g) = 4 then Add(imgs, aT);
  elif not usedV then Add(imgs, aV); usedV := true;
  else Add(imgs, aW); fi;
od;
phi := GroupHomomorphismByImages(Q, A, gens, imgs);
Print("phi ", phi <> fail, "\n");
if phi <> fail then
  P0 := SemidirectProduct(Q, phi, S);
  Print("P0 ", Size(P0), " cl ", NilpotencyClassOfGroup(P0), " d ", RankPGroup(P0),
        " |Z| ", Size(Centre(P0)), "\n");
fi;

# polycyclic collector
F := FreeGroup(IsSyllableWordsFamily, 3);
Print("F ", F <> fail, "\n");
col := SingleCollector(F, [2, 2, 2]);
SetCommutator(col, 1, 2, F.3);
UpdatePolycyclicCollector(col);
Print("single confluent ", IsConfluent(col), "\n");
if IsBound(PcpGroupByCollector) then
  G := PcpGroupByCollector(col);
  Print("pcp ", Size(G), " ab ", IsAbelian(G), "\n");
fi;
Print("DONE10\n");
QUIT;

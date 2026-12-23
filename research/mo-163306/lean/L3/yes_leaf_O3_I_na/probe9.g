# Probe 9: find a working collector / semidirect API, then build the O3 module group.
S := ElementaryAbelianGroup(IsPcGroup, 128);
sp := Pcgs(S);
e1 := sp[1]; e2 := sp[2]; f1 := sp[3]; f2 := sp[4]; rho := sp[5]; z := sp[6]; r3 := sp[7];
imT := [e1*e2, e2*rho, f1, f2, rho, z, r3];
imV := [e1, e2, f1*z, f2, rho, z, r3];
imW := [e1, e2, f1, f2*z, rho, z, r3];
aT := GroupHomomorphismByImages(S, S, sp, imT);
aV := GroupHomomorphismByImages(S, S, sp, imV);
aW := GroupHomomorphismByImages(S, S, sp, imW);
Print("autos ", aT <> fail, " ", aV <> fail, " ", aW <> fail, " orders ",
      Order(aT), " ", Order(aV), " ", Order(aW), "\n");
A := Group(aT, aV, aW);
Print("|A|=", Size(A), "\n");
Q := AbelianGroup(IsPcGroup, [4, 2, 2]);
qp := MinimalGeneratingSet(Q);
Print("qgens ", Length(qp), " ords ", List(qp, Order), "\n");
phi := GroupHomomorphismByImages(Q, A, qp, [aT, aV, aW]);
Print("phi ", phi <> fail, "\n");
if phi <> fail then
  P0 := SemidirectProduct(Q, phi, S);
  Print("P0 ", Size(P0), " class ", NilpotencyClassOfGroup(P0), " d ", RankPGroup(P0), "\n");
fi;

# collector API smoke test: Heisenberg order 8
Print("collector names ", IsBound(FromTheLeftCollector), " ", IsBound(PcpGroupByCollector), " ",
      IsBound(GroupByRws), " ", IsBound(GroupByRwsNC), "\n");
c := FromTheLeftCollector(3);
Print("collector ok ", c <> fail, "\n");
SetRelativeOrder(c, 1, 2);
SetRelativeOrder(c, 2, 2);
SetRelativeOrder(c, 3, 2);
SetCommutator(c, 2, 1, [3, 1]);
UpdatePolycyclicCollector(c);
Print("confluent ", IsConfluent(c), "\n");
G := GroupByRws(c);
Print("heis ", Size(G), " ", IsAbelian(G), "\n");
Print("DONE9\n");
QUIT;

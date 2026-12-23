SizeScreen([4000, 24]);;
F := FreeGroup("a", "b", "c");;
a := F.1;; b := F.2;; c := F.3;;
sg := function(w) return [w, MappedWord(w, [a,b,c], [b,c,a]), MappedWord(w, [a,b,c], [c,a,b])]; end;
rels := Concatenation(sg(a^4), sg(Comm(a,b)^2), sg(Comm(Comm(a,b),c)^2), sg(Comm(Comm(a,b),a)^2));;
G := F / rels;;
epi := EpimorphismPGroup(G, 2, 4);;
P := Image(epi);;
Print("lcs ", List(LowerCentralSeries(P), Size), "\n");
Print("|Z| ", Size(Centre(P)), " |Z cap P'| ", Size(Intersection(Centre(P), DerivedSubgroup(P))), "\n");
Print("|Phi| ", Size(FrattiniSubgroup(P)), " |Agemo| ", Size(Agemo(P, 2, 1)), "\n");
# quotient by gamma_4
g4 := LowerCentralSeries(P)[4];;
Q := P / g4;;
Print("P/g4 | | ", Size(Q), " ab ", AbelianInvariants(Q), " class ", NilpotencyClassOfGroup(Q),
      " |Q'| ", Size(DerivedSubgroup(Q)), "\n");
gens := List(GeneratorsOfGroup(G), x -> Image(epi, x));;
# images in Q
iso := NaturalHomomorphismByNormalSubgroup(P, g4);;
qg := List(gens, x -> Image(iso, x));;
sig := GroupHomomorphismByImages(Q, Q, qg, [qg[2], qg[3], qg[1]]);
Print("sigma on P/g4 ", sig <> fail and IsBijective(sig), "\n");
QUIT;

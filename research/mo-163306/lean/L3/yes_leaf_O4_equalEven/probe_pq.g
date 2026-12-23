SizeScreen([4000, 24]);;
F := FreeGroup("a", "b", "c");;
a := F.1;; b := F.2;; c := F.3;;
sg := function(w) return [w, MappedWord(w, [a,b,c], [b,c,a]), MappedWord(w, [a,b,c], [c,a,b])]; end;
rels := Concatenation(
  sg(a^4),
  sg(Comm(a, b)^2),
  sg(Comm(a, b)^4),
  sg(Comm(Comm(a, b), c)^2),
  sg(Comm(Comm(a, b), a)^2)
);;
G := F / rels;;
epi := EpimorphismPGroup(G, 2, 4);;
P := Image(epi);;
Print("|P| ", Size(P), " ab ", AbelianInvariants(P), " class ", NilpotencyClassOfGroup(P),
      " d ", Length(AbelianInvariants(P)), " |P'| ", Size(DerivedSubgroup(P)), "\n");
gens := List(GeneratorsOfGroup(G), x -> Image(epi, x));;
Print("gen orders ", List(gens, Order), "\n");
sigma := GroupHomomorphismByImages(P, P, gens, [gens[2], gens[3], gens[1]]);
Print("sigma ", sigma <> fail, " bijective ", sigma <> fail and IsBijective(sigma), "\n");
if sigma <> fail and IsBijective(sigma) then
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  Print("P/Phi ", Size(V), "\n");
  s := gens[1] * gens[2] * gens[3];
  N := ClosureGroup(FrattiniSubgroup(P), s);
  Print("|N| ", Size(N), " idx ", Size(P) / Size(N), " abN ", AbelianInvariants(P / N), "\n");
fi;
QUIT;

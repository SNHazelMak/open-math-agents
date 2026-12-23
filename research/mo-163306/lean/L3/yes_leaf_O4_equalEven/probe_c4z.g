SizeScreen([4000, 24]);;
F := FreeGroup("a", "b", "c", "z");;
a := F.1;; b := F.2;; c := F.3;; z := F.4;;
sg := function(w)
  return [w, MappedWord(w, [a, b, c], [b, c, a]), MappedWord(w, [a, b, c], [c, a, b])];
end;
rels := Concatenation(sg(a^4), [z^2], sg(Comm(a, b)^2), sg(Comm(a, z)^2), sg(Comm(Comm(a, b), c)^2));;
G := F / rels;;
epi := EpimorphismPGroup(G, 2, 3);;
Q := Image(epi);;
gens := List(GeneratorsOfGroup(G), x -> Image(epi, x));;
Print("|Q| ", Size(Q), " ab ", AbelianInvariants(Q), " class ", NilpotencyClassOfGroup(Q),
      " lcs ", List(LowerCentralSeries(Q), Size), " expPhi ", Exponent(FrattiniSubgroup(Q)), "\n");
phi := FrattiniSubgroup(Q);;
# forced N: Phi <abc, z>
N := ClosureGroup(phi, [gens[1]*gens[2]*gens[3], gens[4]]);;
Print("|N| ", Size(N), " index ", Size(Q)/Size(N), " Nab ", AbelianInvariants(N), "\n");
hab := NaturalHomomorphismByNormalSubgroup(Q, DerivedSubgroup(Q));;
A := Image(hab);;
gA := IndependentGeneratorsOfAbelianGroup(A);;
ords := List(gA, Order);;
C4 := CyclicGroup(IsPcGroup, 4);; c4 := MinimalGeneratingSet(C4)[1];;
best := [];;
for t in Cartesian(List(ords, function(o) if o mod 4 = 0 then return [1, 3]; else return [0]; fi; end)) do
  hom := GroupHomomorphismByImagesNC(A, C4, gA, List(t, x -> c4^x));
  if Size(Image(hom)) = 4 then
    M := PreImage(hab, Kernel(hom));
    if Size(ClosureGroup(M, N)) = Size(Q) then
      Add(best, AbelianInvariants(M));
    fi;
  fi;
od;
Print("Mabs ", Set(best), "\n");
QUIT;

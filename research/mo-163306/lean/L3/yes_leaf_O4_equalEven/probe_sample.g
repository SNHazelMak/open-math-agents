SizeScreen([4000, 24]);;
F := FreeGroup("a", "b", "c");;
a := F.1;; b := F.2;; c := F.3;;
sg := function(w) return [w, MappedWord(w, [a,b,c], [b,c,a]), MappedWord(w, [a,b,c], [c,a,b])]; end;
rels := Concatenation(sg(a^8), sg(Comm(a,b)^2), sg(Comm(Comm(a,b),c)^2));;
G := F / rels;;
epi := EpimorphismPGroup(G, 2, 4);;
P0 := Image(epi);;
iso0 := NaturalHomomorphismByNormalSubgroup(P0, LowerCentralSeries(P0)[4]);;
Q := Image(iso0);;
gens := List(GeneratorsOfGroup(G), x -> Image(iso0, Image(epi, x)));;
Print("|Q| ", Size(Q), " lcs ", List(LowerCentralSeries(Q), Size), " ab ", AbelianInvariants(Q), "\n");
sig := GroupHomomorphismByImages(Q, Q, gens, [gens[2], gens[3], gens[1]]);;
Print("sigma ", IsBijective(sig), "\n");
cen := Intersection(Centre(Q), FrattiniSubgroup(Q));;
E := Omega(cen, 2, 1);;
Print("|cen| ", Size(cen), " |E| ", Size(E), "\n");

# sigma-closure of a random nonidentity element of E
RandInv := function(targetLog)
  local g, H, i;
  g := Random(E);
  while IsOne(g) do g := Random(E); od;
  H := Subgroup(Q, [g, Image(sig, g), Image(sig, Image(sig, g))]);
  i := 0;
  while LogInt(Size(H), 2) < targetLog and i < 8 do
    g := Random(E);
    H := ClosureGroup(H, [g, Image(sig, g), Image(sig, Image(sig, g))]);
    i := i + 1;
  od;
  return H;
end;

Cheap := function(H)
  return [AbelianInvariants(H), Size(DerivedSubgroup(H)), Size(Centre(H)),
          NilpotencyClassOfGroup(H), Exponent(H), Size(Omega(H, 2, 1))];
end;

best := -1;;
for trial in [1..40] do
  target := 6 + (trial mod 2); # kill 2^6 -> |R|=2^14, or 2^7 -> 2^13
  H := RandInv(target);
  if not IsNormal(Q, H) then continue; fi;
  R := Q / H;
  if Size(R) < 8192 or Size(R) > 16384 then continue; fi;
  rg := List(gens, x -> Image(NaturalHomomorphismByNormalSubgroup(Q, H), x));
  phi := FrattiniSubgroup(R);
  N := ClosureGroup(phi, rg[1] * rg[2] * rg[3]);
  if Size(R) / Size(N) <> 4 then continue; fi;
  hab := NaturalHomomorphismByNormalSubgroup(R, DerivedSubgroup(R));
  A := Image(hab);
  gensA := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gensA, Order);
  if not ForAny(ords, o -> o mod 4 = 0) then continue; fi;
  C4 := CyclicGroup(IsPcGroup, 4); c4 := MinimalGeneratingSet(C4)[1];
  # one odd-on-first-C4-factor kernel, plus the all-equal map if possible
  tuples := [[1, 0, 0], [1, 1, 1], [1, 1, 0], [1, 1, 3]];
  # map using independent gens is not coordinatewise; just try a few surjections
  seen := [];
  localBest := -1;
  for t in Cartesian(List(ords, function(o) if o mod 4 = 0 then return [1, 3]; else return [0]; fi; end)) do
    hom := GroupHomomorphismByImagesNC(A, C4, gensA, List(t, x -> c4 ^ x));
    if hom <> fail and Size(Image(hom)) = 4 then
      M := PreImage(hab, Kernel(hom));
      if Size(ClosureGroup(M, N)) = Size(R) then
        sc := Number([1..6], i -> Cheap(M)[i] = Cheap(N)[i]);
        if sc > localBest then localBest := sc; fi;
      fi;
    fi;
  od;
  Print("trial ", trial, " |R| ", Size(R), " |H| ", Size(H), " match ", localBest,
        " Nab ", AbelianInvariants(N), "\n");
  if localBest > best then best := localBest; fi;
od;
Print("BEST ", best, "\n");
QUIT;

# Probe: P = (K rtimes Q8) / <t^2 z^{-1}>, C3 cycling the three C4's of Q8.
# K = <t> x V, V elementary, Q8 acts on V and fixes t, then amalgamate t^2=z.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

# tau in Aut(Q8): i -> j, j -> ij. Check it has order 3.
Q := SmallGroup(8, 4);;
q := MinimalGeneratingSet(Q);;
Print("Q gens orders ", List(q, Order), " id ", IdGroup(Q), "\n");
# find an order-3 auto cycling the three C4 subgroups
A := AutomorphismGroup(Q);;
el3 := Filtered(AsList(A), x -> Order(x) = 3);;
Print("order3 autos ", Length(el3), "\n");
if Length(el3) > 0 then
  tau := el3[1];
  Print("tau on gens ", List(q, g -> Position(AsList(Q), Image(tau, g))), "\n");
fi;

# Build a small pc semidirect product by hand and compare kernels.
# Generators: i,j,t,v1,v2,v3,z  relative orders 4,4,4,2,2,2,2 would overshoot.
# Use all relative order 2 and set squares via SetPower.
# Order target for probe: 2^7 = 128. Generators i,j,t,u,v,w,z.
O4Build := function(act)
  local g, c, p, i;
  g := GeneratorsOfGroup(FreeGroup(7));
  c := SingleCollector(g, 2);
  # i^2 = j^2 = t^2 = z
  SetPower(c, 1, g[7]);
  SetPower(c, 2, g[7]);
  SetPower(c, 3, g[7]);
  # Q8: j^{-1} i j = i^{-1} = i*z
  SetConjugate(c, 1, 2, g[1] * g[7]);
  # i,j fix t (commute), and act on u,v,w by the supplied central multipliers
  # act is a list of 6 elements in {0,1}: [i on u,v,w | j on u,v,w], commutator = z^bit
  for i in [1..3] do
    if act[i] = 1 then SetConjugate(c, 3 + i, 1, g[3 + i] * g[7]); fi;
    if act[3 + i] = 1 then SetConjugate(c, 3 + i, 2, g[3 + i] * g[7]); fi;
  od;
  # t inverted by? leave commuting with u,v,w for the probe
  p := GroupByRws(c);
  return p;
end;

Cheap := function(G)
  return [Size(G), AbelianInvariants(G), Size(DerivedSubgroup(G)), Size(Centre(G)),
          NilpotencyClassOfGroup(G), Exponent(G), Size(FrattiniSubgroup(G))];
end;

O4Test := function(act)
  local P, g, N, Gs, hab, A, gens, ords, C4, c, tuples, t, hom, seen, M, best, sc;
  P := O4Build(act);
  if not IsInternallyConsistent(Pcgs(P)) then Print("inconsistent ", act, "\n"); return; fi;
  g := Pcgs(P);
  # N = <t,u,v,w,z> = all but i,j. Index?
  N := Subgroup(P, g{[3..7]});
  Print("act ", act, " |P| ", Size(P), " ab ", AbelianInvariants(P),
        " class ", NilpotencyClassOfGroup(P), " |N| ", Size(N),
        " Nnorm ", IsNormal(P, N), " P/N ab ", AbelianInvariants(P/N), "\n");
  if not IsNormal(P, N) or Size(P) / Size(N) <> 4 then return; fi;
  Gs := List([g[1], g[2], g[1] * g[2]], x -> ClosureGroup(N, x));
  Print("  G ", List(Gs, Cheap), "\n");
  # C4 kernels via abelianization
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  if not ForAny(ords, o -> o mod 4 = 0) then Print("  no C4 quotient\n"); return; fi;
  C4 := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0, 1, 2, 3]; else return [0, 2]; fi; end));
  seen := []; best := 0;
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not t in seen then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c ^ x));
      if hom <> fail and Size(Image(hom)) = 4 then
        M := PreImage(hab, Kernel(hom));
        sc := Number([1..7], i -> Cheap(M)[i] = Cheap(N)[i]);
        if sc > best then best := sc; Print("  Mmatch ", sc, "/7 ", Cheap(M), " N ", Cheap(N), "\n"); fi;
      fi;
    fi;
  od;
end;

O4Test([1,0,0, 0,1,0]);
O4Test([1,1,0, 1,0,1]);
O4Test([1,1,1, 1,1,1]);
O4Test([1,0,1, 0,1,1]);
O4Test([0,0,0, 0,0,0]);
QUIT;

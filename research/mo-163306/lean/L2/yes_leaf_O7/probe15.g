# Reduce the order-65536 nonsplit group by central involutions, keeping the four z's.
SizeScreen([8000, 24]);
F := FreeGroup("t","x","y","a","b","z1","z2","z3","z4");
t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5;
z1:=F.6; z2:=F.7; z3:=F.8; z4:=F.9;
basic := [t, x, y, a, b];
r := [t^4, x^4, y^2, a^4, b^2, z1^2, z2^2, z3^2, z4^2,
      x^2 / Comm(a, t),
      Comm(t, x), Comm(t, y), Comm(x, y), Comm(x, b), Comm(y, b)];
for z in [z1, z2, z3, z4] do
  for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
od;
names := ["t", "x", "y", "a", "b"];
Target := function(i, j, k)
  local key;
  key := Concatenation(names[i], names[j], names[k]);
  if key in ["abx", "bax", "axb", "xab"] then return z1; fi;
  if key in ["aby", "bay", "ayb", "yab"] then return z2; fi;
  if key in ["axa", "xaa"] then return z3; fi;
  if key in ["btb", "tbb"] then return z4; fi;
  return One(F);
end;
for i in [1..5] do
  for j in [1..5] do
    for k in [1..5] do
      Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / Target(i, j, k));
    od;
  od;
od;
G := F / r;
hom := EpimorphismPGroup(G, 2, 4);
P := Image(hom);
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
live := Filtered(imgs{[6..9]}, z -> Order(z) > 1);
Z1 := Omega(Centre(P), 2, 1);
Print("|P|=", Size(P), " |Z|=", Size(Centre(P)), " |O1Z|=", Size(Z1),
      " Zab ", AbelianInvariants(Centre(P)), "\n");
# basis of live z's inside Z1
L := Subgroup(P, live);
pc := Pcgs(Z1);
# complement basis: pcgs elements independent of L
comp := [];
span := L;
for g in pc do
  if not g in span then
    Add(comp, g);
    span := ClosureGroup(span, g);
  fi;
od;
Print("comp rank ", Length(comp), "\n");
# need to kill rank 2 (to |Q|=16384) from comp. Enumerate pairs.
best := fail; bestscore := -1; ntry := 0;
pairs := [];
for i in [1..Length(comp)] do
  for j in [i+1..Length(comp)] do
    Add(pairs, [comp[i], comp[j]]);
  od;
od;
Print("pairs ", Length(pairs), "\n");
for pair in pairs do
  K := Subgroup(P, pair);
  if Size(K) <> 4 then continue; fi;
  if ForAny(live, z -> z in K) then continue; fi;
  ntry := ntry + 1;
  nat := NaturalHomomorphismByNormalSubgroup(P, K);
  Q := Image(nat);
  qz := List(live, z -> Image(nat, z));
  if ForAny(qz, z -> Order(z) = 1) then continue; fi;
  ab := AbelianInvariants(Q);
  if Length(ab) < 3 or Length(ab) > 5 then continue; fi;
  if not ForAny(ab, x -> x mod 4 = 0) then continue; fi;
  if NilpotencyClassOfGroup(Q) < 3 then continue; fi;
  # cheap kernel comparison: one C4-kernel vs one C2^2-kernel
  phi := NaturalHomomorphismByNormalSubgroup(Q, FrattiniSubgroup(Q));
  V := Image(phi); vpc := Pcgs(V); d := Length(vpc);
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  # N = kernel of first two independent functionals
  N := fail;
  f1 := funcs[1]; f2 := funcs[2];
  if f1 + f2 in funcs then
    b1 := NullspaceMat(TransposedMat([f1]));
    b2 := NullspaceMat(TransposedMat([f2]));
    K1 := Subgroup(V, List(b1, v -> Product([1..d], s -> vpc[s]^IntFFE(v[s]))));
    K2 := Subgroup(V, List(b2, v -> Product([1..d], s -> vpc[s]^IntFFE(v[s]))));
    N := Intersection(PreImage(phi, K1), PreImage(phi, K2));
  fi;
  if N = fail or IsAbelian(N) then continue; fi;
  sc := Length(ab) * 10 + NilpotencyClassOfGroup(N);
  if Size(DerivedSubgroup(N)) >= 16 then sc := sc + 20; fi;
  if Length(AbelianInvariants(N)) >= 4 then sc := sc + 20; fi;
  if sc > bestscore then
    bestscore := sc; best := Q;
    Print("cand |Q|=", Size(Q), " d=", Length(ab), " ab=", ab,
          " class=", NilpotencyClassOfGroup(Q),
          " Nab=", AbelianInvariants(N), " |N'|=", Size(DerivedSubgroup(N)),
          " classN=", NilpotencyClassOfGroup(N), " dN=", Length(AbelianInvariants(N)),
          " score=", sc, "\n");
  fi;
od;
Print("tried ", ntry, " best ", bestscore, "\n");
if best <> fail and Size(best) = 16384 then
  PrintTo("cand_2.g", "Candidate:=function() return PcGroupCode(",
          CodePcGroup(best), ",", Size(best), "); end;;\n");
  Print("WROTE cand_2.g\n");
fi;
QUIT;

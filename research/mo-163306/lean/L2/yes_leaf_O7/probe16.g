SizeScreen([4000, 24]);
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
tt:=imgs[1]; xx:=imgs[2]; yy:=imgs[3]; aa:=imgs[4]; bb:=imgs[5];
Print("comm orders\n");
for i in [1..5] do
  for j in [i+1..5] do
    Print(names[i], names[j], " ", Order(Comm(imgs[i], imgs[j])), "\n");
  od;
od;
Print("squares t2 a2 x2 ", Order(tt^2), " ", Order(aa^2), " ", Order(xx^2),
      " t2=a2 ", tt^2 = aa^2, " x2=t2 ", xx^2 = tt^2, "\n");
cenP := Centre(P);
elts := Filtered(Elements(cenP), g -> Order(g) = 4);
zspan := Subgroup(P, imgs{[6..9]});
Print("order4 in Z ", Length(elts), "\n");
good := Filtered(elts, g -> not g^2 in zspan);
Print("order4 with square outside z-span ", Length(good), "\n");
if Length(good) = 0 then good := elts; fi;
g := good[1];
Print("using square in z-span ", g^2 in zspan, "\n");
K := Subgroup(P, [g]);
nat := NaturalHomomorphismByNormalSubgroup(P, K);
Q := Image(nat);
Print("QbyC4 |Q|=", Size(Q), " z ", List(imgs{[6..9]}, z -> Order(Image(nat, z))),
      " class ", NilpotencyClassOfGroup(Q), " ab ", AbelianInvariants(Q), "\n");
if Size(Q) = 16384 then
  PrintTo("cand_2.g", "Candidate:=function() return PcGroupCode(",
          CodePcGroup(Q), ",", Size(Q), "); end;;\n");
  Print("WROTE cand_2.g\n");
fi;
Print("|P'| ", Size(DerivedSubgroup(P)), "\n");
QUIT;


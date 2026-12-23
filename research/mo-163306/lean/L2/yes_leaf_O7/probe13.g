# Tight class-3 nonsplit presentation. All triple commutators named.
SizeScreen([8000, 24]);
F := FreeGroup("t","x","y","a","b","z1","z2","z3","z4");
t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5;
z1:=F.6; z2:=F.7; z3:=F.8; z4:=F.9;
basic := [t,x,y,a,b];
zs := [z1,z2,z3,z4];
r := [t^4, x^4, y^2, a^2, b^2, z1^2, z2^2, z3^2, z4^2, x^2/Comm(a,t)];
for z in zs do
  for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
od;
# target for [gi,gj,gk]; identity means force trivial
Target := function(i, j, k)
  local names;
  names := ["t","x","y","a","b"];
  # [a,b,x]=z1 and inverse orientation
  if (names[i]="a" and names[j]="b" and names[k]="x") then return z1; fi;
  if (names[i]="b" and names[j]="a" and names[k]="x") then return z1; fi;
  if (names[i]="a" and names[j]="b" and names[k]="y") then return z2; fi;
  if (names[i]="b" and names[j]="a" and names[k]="y") then return z2; fi;
  if (names[i]="a" and names[j]="x" and names[k]="a") then return z3; fi;
  if (names[i]="x" and names[j]="a" and names[k]="a") then return z3; fi;
  if (names[i]="b" and names[j]="t" and names[k]="b") then return z4; fi;
  if (names[i]="t" and names[j]="b" and names[k]="b") then return z4; fi;
  return One(F);
end;
for i in [1..5] do
  for j in [1..5] do
    for k in [1..5] do
      Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / Target(i, j, k));
    od;
  od;
od;
G := F/r;
hom := EpimorphismPGroup(G, 2, 4);
P := Image(hom);
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
Print("|P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
      " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
      " exp=", Exponent(P), "\n");
Print("z orders ", List(imgs{[6,7,8,9]}, Order),
      " x2=at ", imgs[2]^2 = Comm(imgs[4], imgs[1]),
      " gens orders ", List(imgs{[1..5]}, Order), "\n");
tt:=imgs[1]; xx:=imgs[2]; yy:=imgs[3]; aa:=imgs[4]; bb:=imgs[5];
Print("basic comm orders\n");
for i in [1..5] do
  for j in [i+1..5] do
    Print("  [", i, ",", j, "] ", Order(Comm(imgs[i], imgs[j])), "\n");
  od;
od;
Print("|Z| ", Size(Centre(P)), " |P'| ", Size(DerivedSubgroup(P)),
      " |gamma3| ", Size(LowerCentralSeries(P)[3]), "\n");
D := Subgroup(P, [aa, bb, tt^2, xx^2]);
N := ClosureGroup(D, [tt]);
M := ClosureGroup(D, [xx, yy]);
Print("|D| ", Size(D), " |N| ", Size(N), " |M| ", Size(M),
      " MN ", Size(ClosureGroup(M, N)) = Size(P), "\n");
Print("P/N ", AbelianInvariants(P/N), " P/M ", AbelianInvariants(P/M), "\n");
Print("Nab ", AbelianInvariants(N), " |N'| ", Size(DerivedSubgroup(N)),
      " classN ", NilpotencyClassOfGroup(N), "\n");
Print("Mab ", AbelianInvariants(M), " |M'| ", Size(DerivedSubgroup(M)),
      " classM ", NilpotencyClassOfGroup(M), "\n");
QUIT;

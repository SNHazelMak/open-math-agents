# Clean test: t^2 = [b,t]^2 inside variant A, no spare central generators.
SizeScreen([4000, 24]);
F := FreeGroup("t","x","y","a","b","z3","z4");
t:=F.1; x:=F.2; y:=F.3; a:=F.4; b:=F.5; z3:=F.6; z4:=F.7;
basic := [t,x,y,a,b];
names := ["t","x","y","a","b"];
r := [t^4, x^4, y^2, a^4, b^2, z3^2, z4^2,
      x^2/Comm(a,t), t^2/Comm(b,t)^2,
      Comm(t,x), Comm(t,y), Comm(x,y), Comm(x,b), Comm(y,b),
      Comm(y,a)/Comm(a,b)];
for z in [z3, z4] do
  for g in GeneratorsOfGroup(F) do Add(r, Comm(z, g)); od;
od;
for i in [1..5] do
  for j in [1..5] do
    for k in [1..5] do
      key := Concatenation(names[i], names[j], names[k]);
      if key in ["axa", "xaa"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z3);
      elif key in ["btb", "tbb"] then Add(r, Comm(Comm(basic[i], basic[j]), basic[k]) / z4);
      else Add(r, Comm(Comm(basic[i], basic[j]), basic[k])); fi;
    od;
  od;
od;
G := F/r;
hom := EpimorphismPGroup(G, 2, 4);
P := Image(hom);
imgs := List(GeneratorsOfGroup(G), g -> Image(hom, g));
Print("|P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
      " exp=", Exponent(P), " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
      " z3 z4 ", List(imgs{[6,7]}, Order),
      " tb ", Order(imgs[1]*imgs[5]), "\n");
QUIT;

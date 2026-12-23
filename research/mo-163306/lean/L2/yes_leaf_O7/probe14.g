# Tight nonsplit presentation with Hall-Witt partners, then central reduction.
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
Print("|P|=", Size(P), " class=", NilpotencyClassOfGroup(P),
      " d=", RankPGroup(P), " ab=", AbelianInvariants(P),
      " exp=", Exponent(P), " z ", List(imgs{[6..9]}, Order),
      " gens ", List(imgs{[1..5]}, Order),
      " x2=at ", imgs[2]^2 = Comm(imgs[4], imgs[1]), "\n");
# reduce by central derived involutions, keeping live z's
live := Filtered(imgs{[6..9]}, z -> Order(z) > 1);
C := Intersection(Centre(P), DerivedSubgroup(P));
C := Omega(C, 2, 1);
pc := Pcgs(C);
keep := [];
for z in live do
  if z in C then Add(keep, z); fi;
od;
# express keep in the pcgs and kill a complement
kill := [];
for g in pc do
  if not g in Subgroup(P, Concatenation(keep, kill)) and
     Size(Subgroup(P, Concatenation(keep, kill, [g]))) > Size(Subgroup(P, Concatenation(keep, kill))) then
    # tentatively kill g if the live elements stay independent
    if ForAll(live, z -> not z in Subgroup(P, Concatenation(kill, [g]))) then
      Add(kill, g);
    fi;
  fi;
od;
Print("|C| ", Size(C), " live ", Length(live), " kill ", Length(kill), "\n");
if Length(kill) > 0 then
  K := Subgroup(P, kill);
  Q := P / K;
  qimgs := List(imgs, g -> Image(NaturalHomomorphismByNormalSubgroup(P, K), g));
  Print("Q |Q|=", Size(Q), " class=", NilpotencyClassOfGroup(Q),
        " d=", RankPGroup(Q), " ab=", AbelianInvariants(Q),
        " z ", List(qimgs{[6..9]}, Order), "\n");
  if Size(Q) <= 16384 and Size(Q) >= 8192 then
    PrintTo("cand_2.g", "Candidate:=function() return PcGroupCode(",
            CodePcGroup(Q), ",", Size(Q), "); end;;\n");
    Print("WROTE cand_2.g\n");
  fi;
fi;
QUIT;

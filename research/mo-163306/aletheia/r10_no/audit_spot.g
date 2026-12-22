SizeScreen([4000, 24]);;
t0 := Runtime();;

# 1. Only one abelian group of order 16 has exponent 8, namely C8xC2.
exp8 := [];
for i in [1..NrSmallGroups(16)] do
  g := SmallGroup(16, i);
  if IsAbelian(g) and Exponent(g) = 8 then
    Add(exp8, [i, AbelianInvariants(g)]);
  fi;
od;
if exp8 <> [[5, [2, 8]]] then Error("exp8 ", exp8); fi;
Print("exp8 abelian order 16: ", exp8, "\n");

# 2. In Y=C8xC2^3 every C8xC2 subgroup has the ambient squares, and every
#    order-4 subgroup of such a U contains the ambient fourth-power line.
Y := AbelianGroup(IsPcGroup, [8, 2, 2, 2]);
sq := Subgroup(Y, List(GeneratorsOfGroup(Y), g -> g^2));
if Size(sq) <> 4 or not IsCyclic(sq) then Error("2Y"); fi;
line4 := Subgroup(Y, [MinimalGeneratingSet(sq)[1]^2]);
if Size(line4) <> 2 then Error("4Y"); fi;
AllSubs := function(G)
  return List(ConjugacyClassesSubgroups(G), Representative);
end;
nU := 0;
for U in AllSubs(Y) do
  if Size(U) <> 16 or Exponent(U) <> 8 then continue; fi;
  nU := nU + 1;
  Usq := Subgroup(U, List(GeneratorsOfGroup(U), g -> g^2));
  if Usq <> sq then Error("2U != 2Y"); fi;
  if not ForAll(Filtered(AllSubs(U), H -> Size(H) = 4), H -> IsSubgroup(H, line4)) then
    Error("order-4 misses 4Y");
  fi;
od;
if nU <> 28 then Error("nU ", nU); fi;
Print("C8xC2 subgroups=", nU, " all share 2Y; their order-4 subgroups contain 4Y\n");

# 3. Aut(C4)={1,-1}, both odd. So 2(tau-1) kills a characteristic C4 of squares.
C4 := CyclicGroup(4);
if Size(AutomorphismGroup(C4)) <> 2 then Error("Aut C4"); fi;
if not ForAll(AutomorphismGroup(C4), a -> ForAll(C4, g -> (Image(a, g) * g^-1)^2 = One(C4))) then
  Error("not odd");
fi;
Print("Aut(C4) order 2, both odd\n");

# 4. Every element of order <=4 in Y is a square plus an involution.
two := sq;
Om := Filtered(Y, g -> Order(g) <= 2);
nEl := 0;
for y in Y do
  if Order(y) > 4 then continue; fi;
  nEl := nEl + 1;
  if not ForAny(Elements(two), d -> y * d^-1 in Om) then Error("not double+involution"); fi;
od;
Print("order<=4 elements=", nEl, " all double+involution\n");

# 5. Z=C4xC2^2: an elementary order-4 subgroup missing 2Z lies in a unique
#    order-8 subgroup, and that subgroup is elementary. Confirms review issue 1.
abel4 := AbelianGroup(IsPcGroup, [4, 2, 2]);
twoZ := First(Elements(abel4), g -> Order(g) = 2 and ForAny(Elements(abel4), x -> x^2 = g));
planes := Filtered(List(ConjugacyClassesSubgroups(abel4), Representative), H -> Size(H) = 4 and Exponent(H) = 2 and not (twoZ in H));
if Length(planes) = 0 then Error("no plane"); fi;
for Q0 in planes do
  overs := Filtered(List(ConjugacyClassesSubgroups(abel4), Representative), H -> Size(H) = 8 and IsSubgroup(H, Q0));
  if Length(overs) <> 1 or Exponent(overs[1]) <> 2 then Error("overgroup"); fi;
od;
Print("planes missing 2Z=", Length(planes), " unique elementary order-8 overgroup\n");

# 6. Regular F2[C2^2]-module: each non-identity (g-1) on the augmentation ideal
#    has image the same line.
elV := ElementaryAbelianGroup(4);
gens := GeneratorsOfGroup(elV);
gp := gens[1]; gq := gens[2];
elts := [One(elV), gp, gq, gp*gq];
Mat := function(g)
  local m, i, j, img;
  m := NullMat(4, 4, GF(2));
  for i in [1..4] do
    img := [elts[i], elts[i]*g];
    for j in [1..4] do
      if elts[j] in img then m[i][j] := One(GF(2)); fi;
    od;
  od;
  return m;
end;
basisS := [[1,1,0,0], [1,0,1,0], [1,0,0,1]] * One(GF(2));
Img := function(m)
  return List(basisS, v -> v * m);
end;
imgs := List([gp, gq, gp*gq], g -> Img(Mat(g)));
if not ForAll(imgs, rows -> RankMat(rows) = 1) then Error("socle rank"); fi;
if RankMat(Concatenation(imgs)) <> 1 then Error("socle lines differ"); fi;
Print("regular module: common socle line on S\n");

# 7. Collection in the class-2 group (Z/8) x (Z/2) x (Z/2) with
#    (x,y,w)*(x',y',w') = (x+x', y+y', w+w'+y*(x' mod 2)).
Mul := function(a, b)
  return [(a[1]+b[1]) mod 8, (a[2]+b[2]) mod 2, (a[3]+b[3]+a[2]*(b[1] mod 2)) mod 2];
end;
Inv := function(a)
  local x, y, w, b;
  x := (-a[1]) mod 8; y := a[2];
  w := (-a[3] - a[2]*(x mod 2)) mod 2;
  b := [x, y, w];
  if Mul(a, b) <> [0,0,0] then Error("inv"); fi;
  return b;
end;
d := [1, 0, 0];
c := [0, 1, 0];
comm := Mul(Mul(Mul(Inv(c), Inv(d)), c), d);
dc := Mul(d, c);
lhs := Mul(Mul(dc, dc), Inv(Mul(d, d)));
if lhs <> comm then Error("collection ", lhs, " vs ", comm); fi;
if Mul(comm, comm) <> [0,0,0] then Error("comm order"); fi;
if Mul(comm, d) <> Mul(d, comm) or Mul(comm, c) <> Mul(c, comm) then Error("not central"); fi;
Print("collection (dc)^2 d^{-2} = [c,d], central of order 2\n");

Print("CPU=", Runtime() - t0, "\nDONE audit_spot.g\n");
QUIT;

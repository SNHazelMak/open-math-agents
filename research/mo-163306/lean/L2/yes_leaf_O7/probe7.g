# Dim 10: two Jordan blocks of size 4 plus two fixed vectors. |P|=16384.
SizeScreen([8000, 24]);
n := 10;;
z := Z(2)^0;; o := 0*Z(2);;
t := NullMat(n, n, GF(2));;
for i in [1..n] do t[i][i] := z; od;
t[1][2] := z; t[2][3] := z; t[3][4] := z;
t[5][6] := z; t[6][7] := z; t[7][8] := z;
t := t * One(GL(n, GF(2)));;
Print("order t ", Order(t), " t-moves ", RankMat(t + t^0), "\n");
C := Centralizer(GL(n, GF(2)), t);
Print("|C| ", Size(C), "\n");
# sample commuting involution pairs from C
found := [];;
trials := 0;;
while Length(found) < 8 and trials < 4000 do
  trials := trials + 1;
  x := Random(C); y := Random(C);
  if Order(x) <> 2 or Order(y) <> 2 then continue; fi;
  if x*y <> y*x or Order(x*y) <> 2 then continue; fi;
  if x = y or x*y = x or x*y = y then continue; fi;
  joint := RankMat(Concatenation(TransposedMat(t+t^0), TransposedMat(x+x^0), TransposedMat(y+y^0)));
  if joint < 8 then continue; fi;
  Add(found, [joint, RankMat(x+x^0), RankMat(y+y^0), x, y]);
  Print("hit ", trials, " joint ", joint, "\n");
od;
Print("trials ", trials, " hits ", Length(found), "\n");
if found = [] then QUIT; fi;
Sort(found, function(a,b) return a[1] > b[1]; end);

BuildOne := function(x, y, tag)
  local V, gens, MatToHom, homs, A, Q, gQ, alpha, P, NP, MP;
  V := ElementaryAbelianGroup(2^n);
  gens := GeneratorsOfGroup(V);
  MatToHom := function(m)
    return GroupHomomorphismByImages(V, V, gens,
      List([1..n], i -> Product(List([1..n], j -> gens[j]^Int(m[j][i])))));
  end;
  homs := [MatToHom(t), MatToHom(x), MatToHom(y)];
  if ForAny(homs, h -> h = fail) or List(homs, Order) <> [4,2,2] then
    Print(tag, " hom/order fail ", List(homs, Order), "\n"); return; fi;
  A := Group(homs);
  Q := AbelianGroup([4,2,2]);
  gQ := GeneratorsOfGroup(Q);
  alpha := GroupHomomorphismByImages(Q, A, gQ, homs);
  if alpha = fail then Print(tag, " alpha fail\n"); return; fi;
  P := SemidirectProduct(Q, alpha, V);
  NP := PreImage(Projection(P), Subgroup(Q, [gQ[1]]));
  MP := PreImage(Projection(P), Subgroup(Q, [gQ[2], gQ[3]]));
  Print(tag, " |P| ", Size(P), " class ", NilpotencyClassOfGroup(P),
        " d ", Length(AbelianInvariants(P)), " ab ", AbelianInvariants(P),
        " exp ", Exponent(P), "\n");
  Print("  Mab ", AbelianInvariants(MP), " Nab ", AbelianInvariants(NP), "\n");
  Print("  |M'| ", Size(DerivedSubgroup(MP)), " |N'| ", Size(DerivedSubgroup(NP)),
        " |P'| ", Size(DerivedSubgroup(P)),
        " cM ", NilpotencyClassOfGroup(MP), " cN ", NilpotencyClassOfGroup(NP), "\n");
  Print("  abmaxN ", ForAny(MaximalSubgroupClassReps(NP), IsAbelian),
        " dN ", Length(AbelianInvariants(NP)),
        " |N/N'| ", Index(NP, DerivedSubgroup(NP)),
        " Nel ", IsElementaryAbelian(DerivedSubgroup(NP)), "\n");
  if Length(AbelianInvariants(P)) <= 5 and NilpotencyClassOfGroup(P) >= 3
     and NilpotencyClassOfGroup(NP) >= 3
     and Size(DerivedSubgroup(NP)) >= 16
     and Size(DerivedSubgroup(NP)) < Size(DerivedSubgroup(P))
     and Index(NP, DerivedSubgroup(NP)) >= 64
     and Length(AbelianInvariants(NP)) >= 4
     and not ForAny(MaximalSubgroupClassReps(NP), IsAbelian) then
    PrintTo(Concatenation("cand_", tag, ".g"),
      "Candidate:=function() return PcGroupCode(", CodePcGroup(P), ",", Size(P), "); end;;\n");
    Print("  WROTE cand_", tag, ".g\n");
  else
    Print("  rejected by cheap filters\n");
  fi;
end;

BuildOne(found[1][4], found[1][5], "1");
if Length(found) > 1 then BuildOne(found[2][4], found[2][5], "2"); fi;
QUIT;

# Explicit commuting actions on two Jordan blocks plus two fixed vectors.
SizeScreen([8000, 24]);
n := 10;;
z := Z(2)^0;; o := 0*Z(2);;
Id := NullMat(n, n, GF(2));;
for i in [1..n] do Id[i][i] := z; od;
N := NullMat(n, n, GF(2));;
N[1][2] := z; N[2][3] := z; N[3][4] := z;
N[5][6] := z; N[6][7] := z; N[7][8] := z;
N2 := N*N;;
t := (Id + N) * One(GL(n, GF(2)));;
Print("ord t ", Order(t), "\n");

# block swap S: 1..4 <-> 5..8, fixes 9,10
S := NullMat(n, n, GF(2));;
for i in [1..4] do S[i+4][i] := z; S[i][i+4] := z; od;
S[9][9] := z; S[10][10] := z;

TryPair := function(name, x, y)
  local joint, V, gens, MatToHom, homs, A, Q, gQ, alpha, P, NP, MP;
  x := x * One(GL(n, GF(2))); y := y * One(GL(n, GF(2)));
  if Order(x) <> 2 or Order(y) <> 2 or x*y <> y*x or Order(x*y) <> 2 then
    Print(name, " not a C2^2: ", [Order(x), Order(y), x*y = y*x], "\n"); return;
  fi;
  if x*t <> t*x or y*t <> t*y then Print(name, " does not commute with t\n"); return; fi;
  joint := RankMat(Concatenation(TransposedMat(t+t^0), TransposedMat(x+x^0), TransposedMat(y+y^0)));
  Print(name, " joint ", joint, " x-move ", RankMat(x+x^0), " y-move ", RankMat(y+y^0), "\n");
  if joint < 8 then return; fi;
  V := ElementaryAbelianGroup(2^n);
  gens := GeneratorsOfGroup(V);
  MatToHom := function(m)
    return GroupHomomorphismByImages(V, V, gens,
      List([1..n], i -> Product(List([1..n], j -> gens[j]^Int(m[j][i])))));
  end;
  homs := [MatToHom(t), MatToHom(x), MatToHom(y)];
  Print(name, " hom orders ", List(homs, Order), "\n");
  if List(homs, Order) <> [4, 2, 2] then return; fi;
  A := Group(homs);
  Q := AbelianGroup([4, 2, 2]);
  gQ := GeneratorsOfGroup(Q);
  alpha := GroupHomomorphismByImages(Q, A, gQ, homs);
  if alpha = fail then Print(name, " alpha fail\n"); return; fi;
  P := SemidirectProduct(Q, alpha, V);
  NP := PreImage(Projection(P), Subgroup(Q, [gQ[1]]));
  MP := PreImage(Projection(P), Subgroup(Q, [gQ[2], gQ[3]]));
  Print(name, " |P| ", Size(P), " class ", NilpotencyClassOfGroup(P),
        " d ", Length(AbelianInvariants(P)), " ab ", AbelianInvariants(P),
        " exp ", Exponent(P), "\n");
  Print("  Mab ", AbelianInvariants(MP), " Nab ", AbelianInvariants(NP), "\n");
  Print("  |M'| ", Size(DerivedSubgroup(MP)), " |N'| ", Size(DerivedSubgroup(NP)),
        " |P'| ", Size(DerivedSubgroup(P)),
        " cM ", NilpotencyClassOfGroup(MP), " cN ", NilpotencyClassOfGroup(NP), "\n");
  Print("  abmaxN ", ForAny(MaximalSubgroupClassReps(NP), IsAbelian),
        " dN ", Length(AbelianInvariants(NP)),
        " |N/N'| ", Index(NP, DerivedSubgroup(NP)), "\n");
end;

CopyMat := m -> List(m, row -> ShallowCopy(row));;
# x = I+N^2, y = block swap
TryPair("poly-swap", Id + N2, S);
# x = I+N^2, y = swap plus shear of fixed vectors into the chains
y2 := CopyMat(S);
y2[1][9] := z;  # e9 picks up e1
TryPair("swap-shear", Id + N2, y2);
# x moves fixed vectors, y is swap
x2 := CopyMat(Id + N2);
x2[1][9] := z; x2[5][10] := z;
TryPair("poly-fix", x2, S);
QUIT;

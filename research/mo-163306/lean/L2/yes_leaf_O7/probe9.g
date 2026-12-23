# P = UT(4,Z/4) rtimes C2^2 via diagonal conjugations. Target |P|=16384.
SizeScreen([8000, 24]);
R := Integers mod 4;;
n := 4;;
gens := [];;
for i in [1..n-1] do
  for j in [i+1..n] do
    m := IdentityMat(n, R);
    m[i][j] := One(R);
    Add(gens, m);
  od;
od;
U := Group(gens);
Print("|U| ", Size(U), " class ", NilpotencyClassOfGroup(U),
      " ab ", AbelianInvariants(U), " exp ", Exponent(U),
      " |U'| ", Size(DerivedSubgroup(U)), "\n");
# diagonal involutions d1 = diag(3,1,1,1), d2 = diag(1,3,1,1)
Diag := function(vals)
  local m, i;
  m := IdentityMat(n, R);
  for i in [1..n] do m[i][i] := One(R) * vals[i]; od;
  return m;
end;
ConjAuto := function(d, pc, iso)
  local imgs;
  imgs := List(GeneratorsOfGroup(U), g -> Image(iso, d^-1 * g * d));
  return GroupHomomorphismByImages(pc, pc, GeneratorsOfGroup(pc),
           List(GeneratorsOfGroup(pc), x -> Image(iso, d^-1 * PreImage(iso, x) * d)));
end;
iso := IsomorphismPcGroup(U);
PC := Image(iso);
Print("pc gens ", Length(GeneratorsOfGroup(PC)), "\n");
d1 := Diag([3,1,1,1]); d2 := Diag([1,3,1,1]);
a1 := ConjAuto(d1, PC, iso);
a2 := ConjAuto(d2, PC, iso);
Print("auto orders ", Order(a1), " ", Order(a2), " commute ", a1*a2 = a2*a1, "\n");
if Order(a1) <> 2 or Order(a2) <> 2 then Print("bad auto\n"); else
A := Group([a1, a2]);
Q := AbelianGroup([2,2]);
gQ := GeneratorsOfGroup(Q);
alpha := GroupHomomorphismByImages(Q, A, gQ, [a1, a2]);
P := SemidirectProduct(Q, alpha, PC);
Print("|P| ", Size(P), " class ", NilpotencyClassOfGroup(P),
      " d ", Length(AbelianInvariants(P)), " ab ", AbelianInvariants(P),
      " exp ", Exponent(P), "\n");
NP := PreImage(Projection(P), TrivialSubgroup(Q)); # the UT copy? 
# Projection of semidirect product is onto Q. Kernel is the normal UT.
N := Kernel(Projection(P));
Print("|N| ", Size(N), " Nab ", AbelianInvariants(N),
      " |N'| ", Size(DerivedSubgroup(N)),
      " classN ", NilpotencyClassOfGroup(N),
      " |N/N'| ", Index(N, DerivedSubgroup(N)), "\n");
Print("abmaxN ", ForAny(MaximalSubgroupClassReps(N), IsAbelian), "\n");
# faithfulness: commutator of N with each nontrivial element of Q
# elements of Q inside P
qgens := List(gQ, g -> Image(Embedding(P, 1), g));
Print("q orders ", List(qgens, Order), "\n");
for g in [qgens[1], qgens[2], qgens[1]*qgens[2]] do
  Print("moved ", Size(CommutatorSubgroup(N, Subgroup(P, [g]))) > 1, "\n");
od;
if Length(AbelianInvariants(P)) <= 5 then
  PrintTo("cand_1.g", "Candidate:=function() return PcGroupCode(",
          CodePcGroup(P), ",", Size(P), "); end;;\n");
  Print("WROTE cand_1.g\n");
fi;
fi;
QUIT;

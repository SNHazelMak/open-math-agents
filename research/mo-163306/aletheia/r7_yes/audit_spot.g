SizeScreen([4000, 24]);
LoadPackage("smallgrp");

Print("=== Aut orders blocking A4 ===\n");
Print("|Aut C2|=", Size(AutomorphismGroup(CyclicGroup(2))), "\n");
Print("|Aut C4|=", Size(AutomorphismGroup(CyclicGroup(4))), "\n");
Print("|Aut C2^2|=", Size(AutomorphismGroup(AbelianGroup([2, 2]))), "\n");
Print("|Aut C8|=", Size(AutomorphismGroup(CyclicGroup(8))), "\n");
Print("|Aut C4xC2|=", Size(AutomorphismGroup(AbelianGroup([4, 2]))), "\n");
Print("|Aut C2^3|=", Size(AutomorphismGroup(ElementaryAbelianGroup(8))), "\n");

Print("=== faithful A4-modules on F2^3 ===\n");
A4 := AlternatingGroup(4);
homs := Filtered(AllHomomorphismClasses(A4, GL(3, 2)), f -> Size(Image(f)) = 12);
Print("faithful classes=", Length(homs), "\n");
V4 := DerivedSubgroup(A4);
id3 := IdentityMat(3, GF(2));
bas := IdentityMat(3, GF(2));
for f in homs do
  vecs := [];
  for g in GeneratorsOfGroup(V4) do
    m := Image(f, g);
    for v in bas do
      Add(vecs, v * (m - id3));
    od;
  od;
  Print("dim[W,V]=", Dimension(VectorSpace(GF(2), vecs)),
        " |V-image|=", Size(Group(List(GeneratorsOfGroup(V4), g -> Image(f, g)))), "\n");
od;

Print("=== Krull-Schmidt for Prop 7(4) ===\n");
target := AbelianInvariants(AbelianGroup([2, 2, 2, 4]));
Print("target ", target, "\n");
for inv in [[8], [4, 2], [2, 2, 2]] do
  Y := DirectProduct(AbelianGroup(inv), AbelianGroup([2, 2]));
  Print(inv, " -> ", AbelianInvariants(Y), " match=", AbelianInvariants(Y) = target, "\n");
od;

Print("=== size-argument union is not impossible ===\n");
D16 := AbelianGroup([4, 2, 2]);
n2 := Number(Elements(D16), d -> d^2 = One(D16));
Print("|D|=", Size(D16), " |D[2]|=", n2, " |union|<=", n2 + 3, " 2|D[2]|=", 2 * n2,
      " union fits=", n2 + 3 <= 2 * n2, "\n");

Print("=== abelian normal of index 2 need not have central derived group ===\n");
Dih := DihedralGroup(16);
Print("exp M'=", Exponent(DerivedSubgroup(Dih)),
      " central=", IsSubset(Center(Dih), DerivedSubgroup(Dih)),
      " class=", NilpotencyClassOfGroup(Dih), "\n");

Print("=== class-2 identity [d,z^2]=[d,z]^2 when exp(G')|2 ===\n");
bad := 0;
seen := 0;
for id in [1 .. NumberSmallGroups(32)] do
  G := SmallGroup(32, id);
  if NilpotencyClassOfGroup(G) > 2 then continue; fi;
  if Exponent(DerivedSubgroup(G)) > 2 then continue; fi;
  seen := seen + 1;
  for d in GeneratorsOfGroup(G) do
    for z in GeneratorsOfGroup(G) do
      if Comm(d, z^2) <> Comm(d, z)^2 then bad := bad + 1; fi;
    od;
  od;
od;
Print("class-2 exp-derived-2 groups of order 32: ", seen, " generator failures: ", bad, "\n");

Print("=== abelian F1 search |D|<=16 ===\n");
TestAb := function(n, id)
  local D, A, phi, Z, z, H, zH, emb2, bH, cH, gens, imgs, hom, S, Dp, N, M1, hits, acts;
  D := SmallGroup(n, id);
  if not IsAbelian(D) then return; fi;
  A := AutomorphismGroup(D);
  hits := Filtered(AllHomomorphismClasses(A4, A), f -> Size(Image(f)) = 12);
  if hits = [] then
    Print("D=", n, ",", id, " no faithful A4\n");
    return;
  fi;
  H := DirectProduct(CyclicGroup(IsPermGroup, 4), A4);
  zH := Image(Embedding(H, 1), (1, 2, 3, 4));
  emb2 := Embedding(H, 2);
  bH := Image(emb2, (1, 2)(3, 4));
  cH := Image(emb2, (1, 3)(2, 4));
  acts := 0;
  for phi in hits do
    Z := Centralizer(A, Image(phi));
    for z in Filtered(Elements(Z), x -> Order(x) = 4) do
      gens := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
      imgs := Concatenation([z], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
      hom := GroupHomomorphismByImages(H, A, gens, imgs);
      if hom = fail then continue; fi;
      acts := acts + 1;
      S := SemidirectProduct(H, hom, D);
      Dp := Image(Embedding(S, 2));
      N := ClosureGroup(Dp, Image(Embedding(S, 1), zH));
      M1 := ClosureGroup(Dp, Image(Embedding(S, 1), Group(bH * zH^2, cH)));
      if IsomorphismGroups(M1, N) <> fail then
        Print("WITNESS-LIKE ISO D=", n, ",", id, " |N'|=", Size(DerivedSubgroup(N)),
              " |M1'|=", Size(DerivedSubgroup(M1)), "\n");
      fi;
    od;
  od;
  Print("D=", n, ",", id, " A4-classes=", Length(hits), " order4-central actions=", acts, "\n");
end;
for n in [8, 16] do
  for id in [1 .. NumberSmallGroups(n)] do
    TestAb(n, id);
  od;
od;

Print("=== rebuild 1617 ===\n");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r7_yes/cand_f1_128_1617_1.g");
r := BuildF1_128(1617, 1);
P := r[1]; M1 := r[2]; N := r[3]; D := r[4];
Np := DerivedSubgroup(N);
Mp := DerivedSubgroup(M1);
Pp := DerivedSubgroup(P);
J := Intersection(Mp, Np);
Wgens := GeneratorsOfGroup(D);
cent := function(g)
  return ForAll(Wgens, x -> Comm(x, g) in Np);
end;
outside := Filtered(Elements(P), g -> not g in N and cent(g));
Print("|P|=", Size(P), " |M1|=", Size(M1), " |N|=", Size(N), " |D|=", Size(D), "\n");
Print("|P'|=", Size(Pp), " |M1'|=", Size(Mp), " |N'|=", Size(Np), " |J|=", Size(J), "\n");
Print("P'=M1'N' ", Pp = ClosureGroup(Mp, Np), "\n");
Print("W inv ", AbelianInvariants(D / Np), "\n");
Print("N^ab ", AbelianInvariants(N / Np), "\n");
Print("M1^ab ", AbelianInvariants(M1 / Mp), "\n");
Print("D/M1' ", AbelianInvariants(D / Mp), "\n");
Print("M1' ab ", AbelianInvariants(Mp / DerivedSubgroup(Mp)), " exp M1' ", Exponent(Mp),
      " N' ab ", AbelianInvariants(Np / DerivedSubgroup(Np)), " N' abelian ", IsAbelian(Np), "\n");
Print("class ", NilpotencyClassOfGroup(M1), NilpotencyClassOfGroup(N), "\n");
Print("c1 including 1: M1=", Number(Elements(M1), x -> x^2 = One(M1)),
      " N=", Number(Elements(N), x -> x^2 = One(N)), "\n");
Print("|Omega1| M1=", Size(Omega(M1, 2, 1)), " N=", Size(Omega(N, 2, 1)), "\n");
Print("elements outside N centralising W: ", Length(outside), "\n");
Print("|N':J|=", Size(Np) / Size(J), "\n");
# [W,P] modulo N' as a measure of [W,V]
commP := TrivialSubgroup(D);
for x in Wgens do
  for g in GeneratorsOfGroup(P) do
    commP := ClosureGroup(commP, Comm(x, g));
  od;
od;
Print("|[D,P] N'/N'|=", Size(ClosureGroup(commP, Np)) / Size(Np), "\n");
Print("CPN=ZN ", Centralizer(P, N) = Center(N), " CPM=ZM ", Centralizer(P, M1) = Center(M1), "\n");
Print("SPOTDONE\n");
QUIT;

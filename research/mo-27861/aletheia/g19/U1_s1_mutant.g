Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

RequireU1 := function(test, reason)
  if not test then
    ScreenFail(reason);
  fi;
end;

CentreDataU1 := function(P, m)
  local C, inv, S;
  C := Center(P);
  inv := AbelianInvariants(C);
  S := Omega(C, 2, 1);
  return rec(
    centre := C,
    invariants := inv,
    rank := Length(inv),
    short := Number(inv, q -> q <= m),
    socle := S
  );
end;

ActionDataU1 := function(P, S)
  local B, Bsg, AS, Ssg, restrictions, H, hs, Hcomm, index;
  B := AutomorphismGroup(P);
  Bsg := GeneratorsOfGroup(B);
  AS := AutomorphismGroup(S);
  Ssg := GeneratorsOfGroup(S);
  restrictions := List(Bsg, b ->
    GroupHomomorphismByImages(S, S, Ssg, List(Ssg, x -> Image(b, x)))
  );
  RequireU1(ForAll(restrictions, IsBijective), "restriction is not an automorphism");
  H := Group(restrictions);
  hs := GeneratorsOfGroup(H);
  Hcomm := Subgroup(S, Flat(List(Ssg, x ->
    List(hs, h -> x ^ -1 * Image(h, x))
  )));
  index := Size(S) / Size(Hcomm);
  RequireU1(IsSubgroup(AS, H), "restriction image is not in Aut(S)");
  return rec(B := B, H := H, comm := Hcomm, index := index);
end;

PostCompSuccessorU1 := function(P, m, actionData)
  local C, N, expectedOrder, AOfN, ng, bg, images, phi, Q;
  C := Center(P);
  N := Omega(C, 2, LogInt(m, 2));
  expectedOrder := Product(List(AbelianInvariants(C), q -> Minimum([q, m])));
  RequireU1(Size(N) = expectedOrder, "C_m-to-centre Hom calculation");
  AOfN := AutomorphismGroup(N);
  ng := GeneratorsOfGroup(N);
  bg := GeneratorsOfGroup(actionData.B);
  images := List(bg, b ->
    GroupHomomorphismByImages(N, N, ng, List(ng, x -> Image(b, x)))
  );
  RequireU1(ForAll(images, IsBijective), "Hom action is not automorphic");
  phi := GroupHomomorphismByImages(actionData.B, AOfN, bg, images);
  RequireU1(IsGroupHomomorphism(phi), "postcomposition action is not a homomorphism");
  Q := SemidirectProduct(actionData.B, phi, N);
  RequireU1(Size(Q) = Size(N) * Size(actionData.B), "semidirect order");
  RequireU1(IsPGroup(Q) and PrimePGroup(Q) = 2, "successor is not a 2-group");
  return Q;
end;

catalogueU1 := AllSmallGroups(64);
RequireU1(IdGroup(catalogueU1[29]) = [64, 29], "catalogue id 29");
RequireU1(IdGroup(catalogueU1[50]) = [64, 50], "catalogue id 50");

A4U1 := CyclicGroup(4);
mU1 := Exponent(A4U1);
RequireU1(IsCyclic(A4U1) and mU1 = 4, "cyclic C4 witness");

P0tU1 := SmallGroup(64, 29);
d0tU1 := CentreDataU1(P0tU1, mU1);
a0tU1 := ActionDataU1(P0tU1, d0tU1.socle);
B0tU1 := AutSucc(P0tU1);
RequireU1(IdGroup(P0tU1) = [64, 29], "P0 trivial id");
RequireU1(IsomorphismGroups(a0tU1.B, B0tU1) <> fail, "trusted Aut(P0) trivial");
RequireU1(d0tU1.invariants = [2, 8], "trivial centre type");
RequireU1(d0tU1.rank = 2 and d0tU1.short = 1, "trivial rank-two data");
RequireU1(Size(a0tU1.H) = 1, "expected trivial socle action");
RequireU1(mU1 > 2, "trivial action exponent prediction");
P1tU1 := PostCompSuccessorU1(P0tU1, mU1, a0tU1);
d1tU1 := CentreDataU1(P1tU1, mU1);
RequireU1(d1tU1.short >= 3, "trivial action c-next prediction");

P0nU1 := SmallGroup(64, 50);
d0nU1 := CentreDataU1(P0nU1, mU1);
a0nU1 := ActionDataU1(P0nU1, d0nU1.socle);
B0nU1 := AutSucc(P0nU1);
RequireU1(IdGroup(P0nU1) = [64, 50], "P0 nontrivial id");
RequireU1(IsomorphismGroups(a0nU1.B, B0nU1) <> fail, "trusted Aut(P0) nontrivial");
RequireU1(d0nU1.invariants = [2, 32], "nontrivial centre type");
RequireU1(d0nU1.rank = 2 and d0nU1.short = 1, "nontrivial rank-two data");
RequireU1(Size(a0nU1.H) > 1, "expected nontrivial socle action");
P1nU1 := PostCompSuccessorU1(P0nU1, mU1, a0nU1);
d1nU1 := CentreDataU1(P1nU1, mU1);
RequireU1(d1nU1.invariants = [2, 8], "first C4 successor centre");
RequireU1(d1nU1.short = 1, "first C4 successor short count");
a1nU1 := ActionDataU1(P1nU1, d1nU1.socle);
P2nU1 := PostCompSuccessorU1(P1nU1, mU1, a1nU1);
d2nU1 := CentreDataU1(P2nU1, mU1);
RequireU1(d1nU1.short >= 2, "mutant nontrivial action c-next prediction");
RequireU1(2 * (d0nU1.rank + d1nU1.rank + d2nU1.rank) >= 5 * 3,
  "rank obstruction density");
RequireU1(RankPGroup(P1nU1) >= RankPGroup(a0nU1.H) + 1,
  "successor generation bound");

ScreenPass();

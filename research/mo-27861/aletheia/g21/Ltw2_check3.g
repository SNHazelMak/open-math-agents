# Ltw2 check 3: direct verification of the Inn-ratio formula on built successors.
LoadPackage("autpgrp");;
L2 := n -> LogInt(n,2);;
BuildFA := function(P, B, inv)
  local iso, H, parts, M, labels, gens, i, f, acts, mu, Y, pc;
  iso := IsomorphismPermGroup(B);
  H := Image(iso);
  parts := List(inv, m -> Omega(Centre(P), 2, LogInt(m, 2)));
  M := DirectProduct(parts);
  labels := [];
  for i in [1..Length(parts)] do
    Append(labels, List(GeneratorsOfGroup(parts[i]), z -> [i, z]));
  od;
  gens := List(labels, p -> Image(Embedding(M, p[1]), p[2]));
  f := a -> GroupHomomorphismByImages(M, M, gens,
      List(labels, p -> Image(Embedding(M, p[1]), Image(a, p[2]))));
  acts := List(GeneratorsOfGroup(H), h -> f(PreImagesRepresentative(iso, h)));
  mu := GroupHomomorphismByImages(H, Group(acts), GeneratorsOfGroup(H), acts);
  Y := SemidirectProduct(H, mu, M);
  return Image(IsomorphismPcGroup(Y));
end;;
FixSize := function(B, S)
  return Number(Elements(S), z -> ForAll(GeneratorsOfGroup(B), a -> Image(a,z) = z));
end;;
bad := [];;
for pr in [[16,8],[64,28],[64,30],[128,45],[128,62],[128,68],[128,70]] do
  P := SmallGroup(pr[1], pr[2]);
  B := AutomorphismGroup(P);
  ZP := Centre(P); ZB := Centre(B);
  ucs := UpperCentralSeries(P); Z2 := ucs[Length(ucs)-2];
  # Y = (Z2/ZP)^B computed from P, and ZP(B) cap Inn computed in B
  Yp := Number(RightTransversal(Z2, ZP), g -> ForAll(GeneratorsOfGroup(B), a -> Image(a,g)/g in ZP));
  Inn := Group(List(GeneratorsOfGroup(P), g -> ConjugatorAutomorphism(P, g)));
  Yb := Size(Intersection(ZB, Inn));
  for inv in [[2],[2,2]] do
    m := Maximum(inv);
    K := B;
    for z in GeneratorsOfGroup(Omega(ZP,2,L2(m))) do K := Stabilizer(K, z, OnPoints); od;
    W := Intersection(ZB, K);
    mMB := Product(inv, mk -> Size(Omega(ZP,2,L2(mk)))/FixSize(B, Omega(ZP,2,L2(mk))));
    IW := ClosureGroup(Inn, W);
    formula := mMB * (Size(B)/Size(IW)) / Yp;          # predicted |Inn F|/|Inn P|
    F := BuildFA(P, B, inv);
    direct := (Size(F)/Size(Centre(F))) / (Size(P)/Size(ZP));
    zf := Size(Centre(F)) = (Size(Omega(ZP,2,L2(m)))^Length(inv)/mMB) * Size(W);
    Print("PAIR ", pr, " A=", inv, " |ZP|=", AbelianInvariants(ZP), " Y=", Yp, "/", Yb,
          " |M:M^B|=", mMB, " |B:InnW|=", Size(B)/Size(IW),
          " formula=", formula, " direct=", direct, " ZFcheck=", zf,
          " expZ(F)=", Exponent(Centre(F)), " |F|=", Size(F), "\n");
    if formula <> direct or Yp <> Yb or not zf then Add(bad, [pr, inv]); fi;
  od;
od;
if bad = [] then Print("Ltw2 CHECK3 PASS\n"); else Print("Ltw2 CHECK3 FAIL ", bad, "\n"); fi;
QUIT;


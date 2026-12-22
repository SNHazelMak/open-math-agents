# Round 6 YES candidate: split fixed-kernel family S = D x| (C4 x A4), D = SmallGroup(64,138),
# first action (in GAP 4.16.1 AllHomomorphismClasses order) with c acting non-trivially on D.
# P = D x| (C4 x V), N = D x| C4, M = D x| V.  Obstruction: see draft_1.md, Section 3.
Candidate := function()
  local H, zH, A4, emb2, VH, cH, D, A, ha, phi, Z, zcl, z, gensH, imgsH, hom, S, Dp, P;
  H := DirectProduct(CyclicGroup(IsPermGroup, 4), AlternatingGroup(4));
  zH := Image(Embedding(H, 1), (1,2,3,4));
  A4 := AlternatingGroup(4); emb2 := Embedding(H, 2);
  VH := Image(emb2, Group((1,2)(3,4), (1,3)(2,4)));
  cH := Image(emb2, (1,2,3));
  D := SmallGroup(64, 138);
  A := AutomorphismGroup(D);
  ha := AllHomomorphismClasses(A4, A);
  for phi in ha do
    if Image(phi, (1,2,3)) = One(A) then continue; fi;
    Z := Centralizer(A, Image(phi));
    zcl := List(Filtered(ConjugacyClasses(Z), cl -> 4 mod Order(Representative(cl)) = 0), Representative);
    for z in zcl do
      gensH := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
      imgsH := Concatenation([z], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
      hom := GroupHomomorphismByImages(H, A, gensH, imgsH);
      if hom = fail then continue; fi;
      S := SemidirectProduct(H, hom, D);
      Dp := Image(Embedding(S, 2));
      P := ClosureGroup(Dp, Image(Embedding(S, 1), ClosureGroup(VH, zH)));
      return Image(IsomorphismPcGroup(P));
    od;
  od;
  return fail;
end;



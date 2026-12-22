# Round 7 YES draft 2: F1 at |D|=128, D = SmallGroup(128,1617), first admissible action (nh=1) of moved128.g.
# Designated kernels: N = D x| <z>, M1 = D x| <b z^2, c>.  Not a witness (see draft_2 section 6).
BuildF1_128 := function(id, which)
  local D, A, A4, H, zH, emb2, bH, cH, ha, Fr, phi, Z, zcl, z, comm, Ndz, nh, hom, S, Dp, N, M1, P, iso, gensH, imgsH;
  A4 := AlternatingGroup(4);
  H := DirectProduct(CyclicGroup(IsPermGroup, 4), A4);
  zH := Image(Embedding(H, 1), (1,2,3,4)); emb2 := Embedding(H, 2);
  bH := Image(emb2, (1,2)(3,4)); cH := Image(emb2, (1,3)(2,4));
  D := SmallGroup(128, id); A := AutomorphismGroup(D); Fr := FrattiniSubgroup(D);
  ha := Filtered(AllHomomorphismClasses(A4, A), f -> Size(Image(f)) = 12);
  ha := Filtered(ha, f -> ForAny(GeneratorsOfGroup(D), x -> not x^-1 * Image(Image(f, (1,2)(3,4)), x) in Fr));
  nh := 0;
  for phi in ha do
    Z := Centralizer(A, Image(phi));
    zcl := List(Filtered(ConjugacyClasses(Z), cl -> Order(Representative(cl)) = 4), Representative);
    for z in zcl do
      comm := List(GeneratorsOfGroup(D), x -> x^-1 * Image(z, x));
      Ndz := NormalClosure(D, ClosureGroup(DerivedSubgroup(D), comm));
      if Size(Ndz) <> 16 or not IsSubset(Ndz, Fr) then continue; fi;
      nh := nh + 1;
      if nh = which then
        gensH := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
        imgsH := Concatenation([z], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
        hom := GroupHomomorphismByImages(H, A, gensH, imgsH);
        S := SemidirectProduct(H, hom, D);
        Dp := Image(Embedding(S, 2));
        N := ClosureGroup(Dp, Image(Embedding(S, 1), zH));
        M1 := ClosureGroup(Dp, Image(Embedding(S, 1), Group(bH * zH^2, cH)));
        P := ClosureGroup(Dp, Image(Embedding(S, 1), Group(zH, bH, cH)));
        iso := IsomorphismPcGroup(P);
        return [Image(iso), Image(iso, M1), Image(iso, N), Image(iso, Dp)];
      fi;
    od;
  od;
  return fail;
end;;
Candidate := function()
  return BuildF1_128(1617, 1)[1];
end;;


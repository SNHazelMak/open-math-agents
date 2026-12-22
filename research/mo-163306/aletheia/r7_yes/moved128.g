# Round 7 YES, draft 2: split MOVED-kernel family F1 at |D| = 128 (|P| = 2048).
# Prefilters are NECESSARY conditions proved in draft_2 Prop. 7: d(D) >= 3, A4 faithful on D/Phi(D),
# and N' = D'[D,z] of order exactly 16 containing Phi(D) (so D/N' = C2^3 with A4 faithful).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
if not IsBound(FAMIDS) then FAMIDS := [1..NrSmallGroups(128)]; fi;
FAMORD := 128;;
if not IsBound(AUTCAP) then AUTCAP := 2*10^6; fi;
H := DirectProduct(CyclicGroup(IsPermGroup, 4), AlternatingGroup(4));;
zH := Image(Embedding(H, 1), (1,2,3,4));;
A4 := AlternatingGroup(4);;
emb2 := Embedding(H, 2);;
bH := Image(emb2, (1,2)(3,4));; cH := Image(emb2, (1,3)(2,4));;
Inv7 := function(X)
  return [Size(DerivedSubgroup(X)), AbelianInvariants(X), AbelianInvariants(DerivedSubgroup(X)),
          AbelianInvariants(Centre(X)), Exponent(X), NilpotencyClassOfGroup(X), Size(Omega(X, 2, 1)),
          AbelianInvariants(FrattiniSubgroup(X)),
          Collected(List(ConjugacyClasses(X), c -> [Order(Representative(c)), Size(c)]))];
end;;
stats := rec(D := 0, capped := 0, acts := 0, invmatch := 0, iso := 0, sep := List([1..10], i -> 0));;
Run := function()
  local id, D, A, ha, phi, img, Z, zcl, z, hom, S, P, Dp, M1, N, iso, gensH, imgsH, iM, iN, sep, nh, region, PD, Nd,
        M1d, Fr, nat, Q, ok, Ndz, comm, x, y;
  for id in FAMIDS do
    D := SmallGroup(FAMORD, id);
    if IsAbelian(D) or RankPGroup(D) < 3 then continue; fi;
    A := AutomorphismGroup(D);
    if Size(A) mod 3 <> 0 then continue; fi;
    if Size(A) > AUTCAP then stats.capped := stats.capped + 1; Print("CAPPED ", id, " ", Size(A), "\n"); continue; fi;
    stats.D := stats.D + 1;
    Fr := FrattiniSubgroup(D);
    ha := Filtered(AllHomomorphismClasses(A4, A), f -> Size(Image(f)) = 12);
    # V must act nontrivially on D/Phi(D)
    ha := Filtered(ha, f -> ForAny(List([(1,2)(3,4)], g -> Image(f, g)),
             a -> ForAny(GeneratorsOfGroup(D), x -> not x^-1 * Image(a, x) in Fr)));
    nh := 0;
    for phi in ha do
      img := Image(phi);
      Z := Centralizer(A, img);
      zcl := List(Filtered(ConjugacyClasses(Z), cl -> Order(Representative(cl)) = 4), Representative);
      for z in zcl do
        comm := List(GeneratorsOfGroup(D), x -> x^-1 * Image(z, x));
        Ndz := NormalClosure(D, ClosureGroup(DerivedSubgroup(D), comm));
        if Size(Ndz) <> 16 or not IsSubset(Ndz, Fr) then continue; fi;
        nh := nh + 1; stats.acts := stats.acts + 1;
        gensH := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
        imgsH := Concatenation([z], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
        hom := GroupHomomorphismByImages(H, A, gensH, imgsH);
        S := SemidirectProduct(H, hom, D);
        Dp := Image(Embedding(S, 2));
        N := ClosureGroup(Dp, Image(Embedding(S, 1), zH));
        M1 := ClosureGroup(Dp, Image(Embedding(S, 1), Group(bH * zH^2, cH)));
        P := ClosureGroup(Dp, Image(Embedding(S, 1), Group(zH, bH, cH)));
        iso := IsomorphismPcGroup(P);
        P := Image(iso); N := Image(iso, N); M1 := Image(iso, M1);
        PD := DerivedSubgroup(P); Nd := DerivedSubgroup(N); M1d := DerivedSubgroup(M1);
        region := [Size(Nd) >= 16, Size(Nd) < Size(PD), Size(Centralizer(P, N)) = Size(Centre(N)),
                   IsSubset(Intersection(M1, N), Omega(Centre(P), 2, 1)), Size(Intersection(M1d, Nd)) > 1];
        iM := Inv7(M1); iN := Inv7(N);
        sep := First([1..Length(iM)], i -> iM[i] <> iN[i]);
        if sep <> fail then
          stats.sep[sep] := stats.sep[sep] + 1;
          Print("SEP ", [FAMORD, id], " nh=", nh, " stage=", sep, " match=", Number([1..Length(iM)], i -> iM[i] = iN[i]),
                "/9 |P'|=", Size(PD), " |M1'|=", Size(M1d), " region=", region, " diff=",
                Filtered([1..9], i -> iM[i] <> iN[i]), "\n");
          continue;
        fi;
        stats.invmatch := stats.invmatch + 1;
        Print("INVMATCH ", [FAMORD, id], " nh=", nh, " region=", region, " z=", z, " A4gens=", imgsH, "\n");
        if IsomorphismGroups(M1, N) <> fail then
          stats.iso := stats.iso + 1;
          Print("WITNESS ", [FAMORD, id], " nh=", nh, "\n");
        else
          Print("NONISO ", [FAMORD, id], " nh=", nh, "\n");
        fi;
      od;
    od;
    Print("DONE ", [FAMORD, id], " |Aut|=", Size(A), " A4=", Length(ha), " nh=", nh, "\n");
  od;
  Print("FINAL ", stats, "\n");
end;;
Run();
QUIT;

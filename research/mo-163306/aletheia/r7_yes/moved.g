# Round 7 YES: MOVED-kernel split family.
# S = D x| (C4 x A4), P = D x| (C4 x V), N = D x| <z>, M0 = D x| V (fixed by c), and the moved kernels
# M1 = D x| <b z^2, c'> (V = <b,c'>), which c (order 3 in A4) permutes with two others.  c fixes N and D and cycles
# G1, G2, G3 = D x| <z, v>, so (P, M1, N) is a witness iff M1 ~= N.  Round 6 only tested M0.
# rho(z) must have order exactly 4 (else M1 ~= M0, fixed-kernel case, excluded at |P| < 4096) and rho(A4) ~= A4.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
if not IsBound(FAMIDS) then FAMIDS := [1..NrSmallGroups(64)]; fi;
if not IsBound(FAMORD) then FAMORD := 64; fi;
if not IsBound(AUTCAP) then AUTCAP := 10^7; fi;
H := DirectProduct(CyclicGroup(IsPermGroup, 4), AlternatingGroup(4));;
zH := Image(Embedding(H, 1), (1,2,3,4));;
A4 := AlternatingGroup(4);;
emb2 := Embedding(H, 2);;
bH := Image(emb2, (1,2)(3,4));; cH := Image(emb2, (1,3)(2,4));;
VH := Group(bH, cH);;

Inv7 := function(X)
  return [Size(DerivedSubgroup(X)), AbelianInvariants(X), AbelianInvariants(DerivedSubgroup(X)),
          AbelianInvariants(Centre(X)), Exponent(X), NilpotencyClassOfGroup(X), Size(Omega(X, 2, 1)),
          AbelianInvariants(FrattiniSubgroup(X)),
          Collected(List(ConjugacyClasses(X), c -> [Order(Representative(c)), Size(c)]))];
end;;

stats := rec(D := 0, homs := 0, invmatch := 0, iso := 0, sep := List([1..10], i -> 0));;

Run := function()
  local id, D, A, ha, phi, img, Z, zcl, z, hom, S, P, Dp, M0, M1, N, iso, gensH, imgsH, iM, iN, sep, nh, region, PD, Nd,
        M1d, ZP;
  for id in FAMIDS do
    D := SmallGroup(FAMORD, id);
    if IsAbelian(D) then continue; fi;
    A := AutomorphismGroup(D);
    if Size(A) mod 3 <> 0 or Size(A) > AUTCAP then continue; fi;
    stats.D := stats.D + 1;
    ha := Filtered(AllHomomorphismClasses(A4, A), f -> Size(Image(f)) = 12);
    nh := 0;
    for phi in ha do
      img := Image(phi);
      Z := Centralizer(A, img);
      zcl := List(Filtered(ConjugacyClasses(Z), cl -> Order(Representative(cl)) = 4), Representative);
      for z in zcl do
        nh := nh + 1;
        stats.homs := stats.homs + 1;
        gensH := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
        imgsH := Concatenation([z], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
        hom := GroupHomomorphismByImages(H, A, gensH, imgsH);
        if hom = fail then continue; fi;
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
                "/", Length(iM), " region=", region, " M1=", iM[sep], " N=", iN[sep], "\n");
          continue;
        fi;
        stats.invmatch := stats.invmatch + 1;
        Print("INVMATCH ", [FAMORD, id], " nh=", nh, " region=", region, " z=", z, " A4gens=", imgsH, "\n");
        if (Size(N) <= 256 and IdGroup(N) = IdGroup(M1)) or (Size(N) > 256 and IsomorphismGroups(M1, N) <> fail) then
          stats.iso := stats.iso + 1;
          Print("WITNESS ", [FAMORD, id], " nh=", nh, " z=", z, " A4gens=", imgsH, "\n");
        else
          Print("NONISO ", [FAMORD, id], " nh=", nh, "\n");
        fi;
      od;
    od;
    Print("DONE ", [FAMORD, id], " |Aut|=", Size(A), " nh=", nh, " stats=", stats, "\n");
  od;
  Print("FINAL ", stats, "\n");
end;;
Run();
QUIT;

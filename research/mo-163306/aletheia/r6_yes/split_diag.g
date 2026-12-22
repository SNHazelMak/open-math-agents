# Round 6 YES: split fixed-kernel family S = D x| (C4 x A4), P = D x| (C4 x V), M = D x| V, N = D x| C4,
# with D nonabelian of order 64 (|P| = 1024).  c (order 3 in A4) fixes M, N, D and cycles G1, G2, G3,
# so only M ~ N is needed.  Sieve order: necessary open-region conditions, then c_k(M) = c_k(N) for all k,
# then cheap invariants, then IsomorphismGroups.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
if not IsBound(FAMIDS) then FAMIDS := [1..NrSmallGroups(64)]; fi;
if not IsBound(FAMORD) then FAMORD := 64; fi;
H := DirectProduct(CyclicGroup(IsPermGroup, 4), AlternatingGroup(4));;
zH := Image(Embedding(H, 1), (1,2,3,4));;
A4 := AlternatingGroup(4);;
emb2 := Embedding(H, 2);;
VH := Image(emb2, Group((1,2)(3,4), (1,3)(2,4)));;
cH := Image(emb2, (1,2,3));;

Inv6 := function(X)
  return [Size(DerivedSubgroup(X)), AbelianInvariants(X), AbelianInvariants(DerivedSubgroup(X)), Exponent(X),
          AbelianInvariants(Centre(X)), NilpotencyClassOfGroup(X), Size(Omega(X, 2, 1)),
          AbelianInvariants(FrattiniSubgroup(X)),
          Collected(List(ConjugacyClasses(X), c -> [Order(Representative(c)), Size(c)]))];
end;;

stats := rec(D := 0, homs := 0, region := 0, ck := 0, inv := 0, iso := 0, sep := List([1..10], i -> 0));;
best := [];;

Run := function()
  local id, D, A, ha, phi, img, Z, zcl, z, hom, S, iso, P, Dp, M, N, Mp, Np, Md, Nd, J, ckM, ckN, k, e, iM, iN, sep, i,
        el, cimg, gensH, imgsH, ordM, ordN, nh, PD;
  for id in FAMIDS do
    D := SmallGroup(FAMORD, id);
    if IsAbelian(D) then continue; fi;
    A := AutomorphismGroup(D);
    if Size(A) mod 3 <> 0 or Size(A) > 2*10^6 then continue; fi;
    stats.D := stats.D + 1;
    ha := AllHomomorphismClasses(A4, A);
    nh := 0;
    for phi in ha do
      img := Image(phi);
      Z := Centralizer(A, img);
      zcl := List(Filtered(ConjugacyClasses(Z), cl -> 4 mod Order(Representative(cl)) = 0), Representative);
      for z in zcl do
        nh := nh + 1;
        if nh > 60 then break; fi;
        stats.homs := stats.homs + 1;
        gensH := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
        imgsH := Concatenation([z], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
        hom := GroupHomomorphismByImages(H, A, gensH, imgsH);
        if hom = fail then continue; fi;
        S := SemidirectProduct(H, hom, D);
        Dp := Image(Embedding(S, 2));
        Mp := ClosureGroup(Dp, Image(Embedding(S, 1), VH));
        Np := ClosureGroup(Dp, Image(Embedding(S, 1), zH));
        P := ClosureGroup(Mp, Np);
        iso := IsomorphismPcGroup(P);
        P := Image(iso); M := Image(iso, Mp); N := Image(iso, Np);
        # open region filters (necessary conditions proved in rounds 1-5)
        Md := DerivedSubgroup(M); Nd := DerivedSubgroup(N); PD := DerivedSubgroup(P);
        Print("REASON ", [FAMORD, id], " nh=", nh, " MNPd=", [Size(Md), Size(Nd), Size(PD)], " J=", Size(Intersection(Md, Nd)), " clM=", NilpotencyClassOfGroup(M), " CD=", IdGroup(Centralizer(Dp, Image(Embedding(S,1), cH))), "\n");
        if Size(Md) <> Size(Nd) or Size(Md) < 8 or Size(Md) >= Size(PD) then stats.sep[1] := stats.sep[1] + 1; continue; fi;
        if Size(Intersection(Md, Nd)) = 1 then stats.sep[1] := stats.sep[1] + 1; continue; fi;
        if NilpotencyClassOfGroup(M) <= 2 and IsElementaryAbelian(Md) then stats.sep[1] := stats.sep[1] + 1; continue; fi;
        if Length(MinimalGeneratingSet(Md)) <= 2 and IsCyclic(Agemo(PD, 2)) then stats.sep[1] := stats.sep[1] + 1; continue; fi;
        stats.region := stats.region + 1;
        e := Log(Exponent(P), 2);
        ordM := Collected(List(AsList(M), Order)); ordN := Collected(List(AsList(N), Order));
        if ordM <> ordN then stats.sep[2] := stats.sep[2] + 1;
          Print("CK ", [FAMORD, id], " nh=", nh, " ordM=", ordM, " ordN=", ordN, "\n"); continue; fi;
        stats.ck := stats.ck + 1;
        iM := Inv6(M); iN := Inv6(N);
        sep := First([1..Length(iM)], i -> iM[i] <> iN[i]);
        if sep <> fail then stats.sep[3] := stats.sep[3] + 1;
          Print("INVSEP ", [FAMORD, id], " nh=", nh, " stage=", sep, " M=", iM[sep], " N=", iN[sep], "\n"); continue; fi;
        stats.inv := stats.inv + 1;
        Print("KEYMATCH ", [FAMORD, id], " nh=", nh, "\n");
        if IsomorphismGroups(M, N) <> fail then
          stats.iso := stats.iso + 1;
          Print("WITNESS ", [FAMORD, id], " nh=", nh, " gens=", GeneratorsOfGroup(P), "\n");
        fi;
      od;
    od;
    Print("DONE ", [FAMORD, id], " |Aut|=", Size(A), " nh=", nh, " stats=", stats, "\n");
  od;
  Print("FINAL ", stats, "\n");
end;;
Run();
QUIT;



# Round 7 YES draft 2: F2 at |D|=128 with the necessary prefilters of draft_2 Prop. 7 (d(D)>=3, V nontrivial on D/Phi(D),
# N' = D'[D,alpha] of order 16 containing Phi(D)).
# Round 7 YES: MOVED-kernel family, non-split in the C4 direction.
# P = < D, z, b, c > with b, c involutions acting on D by rho(V) (rho : A4 -> Aut D injective), z acting by alpha in
# C_Aut(D)(rho(A4)), z^4 = d in D with alpha^4 = inn(d), d fixed by rho(A4) and alpha.  The element t of order 3 of A4
# acts on P fixing D, z, N = <D, z> and cycling G_i = <N, v>.  M1 = <D, b z^2, c> is a moved C4-kernel; witness iff M1 ~= N.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
if not IsBound(FAMIDS) then FAMIDS := [1..NrSmallGroups(128)]; fi;
FAMORD := 128;;
if not IsBound(AUTCAP) then AUTCAP := 2*10^6; fi;
A4 := AlternatingGroup(4);;

Inv7 := function(X)
  return [Size(DerivedSubgroup(X)), AbelianInvariants(X), AbelianInvariants(DerivedSubgroup(X)),
          AbelianInvariants(Centre(X)), Exponent(X), NilpotencyClassOfGroup(X), Size(Omega(X, 2, 1)),
          AbelianInvariants(FrattiniSubgroup(X)),
          Collected(List(ConjugacyClasses(X), c -> [Order(Representative(c)), Size(c)]))];
end;;

stats := rec(D := 0, acts := 0, built := 0, invmatch := 0, iso := 0, sep := List([1..10], i -> 0), best := 0);;

Run := function()
  local id, D, A, ha, phi, U, Z, al, inn, d0, ZD, dl, d, o, H, zH, emb2, bH, cH, gensH, imgsH, hom, S, e1, e2, Dp,
        w, Ps, nat, P, N, M1, iM, iN, sep, nh, region, PD, Nd, M1d, alcl, sc, iso, f, zS, bS, cS, Fr, Ndz;
  for id in FAMIDS do
    D := SmallGroup(FAMORD, id);
    if IsAbelian(D) or RankPGroup(D) < 3 then continue; fi;
    A := AutomorphismGroup(D);
    if Size(A) mod 3 <> 0 or Size(A) > AUTCAP then continue; fi;
    stats.D := stats.D + 1;
    ha := Filtered(AllHomomorphismClasses(A4, A), f -> Size(Image(f)) = 12);
    Fr := FrattiniSubgroup(D);
    ha := Filtered(ha, f -> ForAny(GeneratorsOfGroup(D), x -> not x^-1 * Image(Image(f, (1,2)(3,4)), x) in Fr));
    ZD := Centre(D);
    nh := 0;
    for phi in ha do
      U := Image(phi);
      Z := Centralizer(A, U);
      alcl := List(ConjugacyClasses(Z), Representative);
      for al in alcl do
        if not (8 mod Order(al) = 0) then continue; fi;
        if not IsInnerAutomorphism(al^4) then continue; fi;
        Ndz := NormalClosure(D, ClosureGroup(DerivedSubgroup(D), List(GeneratorsOfGroup(D), x -> x^-1 * Image(al, x))));
        if Size(Ndz) <> 16 or not IsSubset(Ndz, Fr) then continue; fi;
        if ForAll(GeneratorsOfGroup(D), x -> x^-1 * Image(Image(phi, (1,2)(3,4)), x) in Ndz) then continue; fi;
        d0 := ConjugatorOfConjugatorIsomorphism(al^4);
        dl := Filtered(AsList(RightCoset(ZD, d0)),
                x -> ForAll(GeneratorsOfGroup(U), u -> Image(u, x) = x) and Image(al, x) = x);
        for d in dl do
          if d = One(D) and Order(al) <= 2 then continue; fi;
          nh := nh + 1; stats.acts := stats.acts + 1;
          o := Order(d);
          H := DirectProduct(CyclicGroup(IsPermGroup, 4 * o), A4);
          zH := Image(Embedding(H, 1), MinimalGeneratingSet(Source(Embedding(H, 1)))[1]);
          emb2 := Embedding(H, 2);
          bH := Image(emb2, (1,2)(3,4)); cH := Image(emb2, (1,3)(2,4));
          gensH := Concatenation([zH], List(GeneratorsOfGroup(A4), g -> Image(emb2, g)));
          imgsH := Concatenation([al], List(GeneratorsOfGroup(A4), g -> Image(phi, g)));
          hom := GroupHomomorphismByImages(H, A, gensH, imgsH);
          if hom = fail then continue; fi;
          S := SemidirectProduct(H, hom, D);
          e1 := Embedding(S, 1); e2 := Embedding(S, 2);
          Dp := Image(e2);
          Ps := ClosureGroup(Dp, List([zH, bH, cH], x -> Image(e1, x)));
          w := Image(e1, zH)^4 * Image(e2, d)^-1;
          if not ForAll(GeneratorsOfGroup(Ps), g -> g * w = w * g) then
            w := Image(e1, zH)^4 * Image(e2, d);
            if not ForAll(GeneratorsOfGroup(Ps), g -> g * w = w * g) then
              Print("NOTCENTRAL ", [FAMORD, id], " nh=", nh, "\n"); continue;
            fi;
          fi;
          iso := IsomorphismPcGroup(Ps);
          nat := NaturalHomomorphismByNormalSubgroup(Image(iso), Subgroup(Image(iso), [Image(iso, w)]));
          f := CompositionMapping(nat, iso);
          P := Image(f);
          if Size(P) <> 16 * Size(D) then Print("BADSIZE ", [FAMORD, id], " nh=", nh, "\n"); continue; fi;
          zS := Image(e1, zH); bS := Image(e1, bH); cS := Image(e1, cH);
          N := Image(f, ClosureGroup(Dp, zS));
          M1 := Image(f, ClosureGroup(Dp, [bS * zS^2, cS]));
          stats.built := stats.built + 1;
          PD := DerivedSubgroup(P); Nd := DerivedSubgroup(N); M1d := DerivedSubgroup(M1);
          region := [Size(Nd) >= 16, Size(Nd) < Size(PD), Size(Centralizer(P, N)) = Size(Centre(N)),
                     IsSubset(Intersection(M1, N), Omega(Centre(P), 2, 1)), Size(Intersection(M1d, Nd)) > 1];
          iM := Inv7(M1); iN := Inv7(N);
          sc := Number([1..Length(iM)], i -> iM[i] = iN[i]);
          if sc > stats.best then stats.best := sc; fi;
          sep := First([1..Length(iM)], i -> iM[i] <> iN[i]);
          if sep <> fail then
            stats.sep[sep] := stats.sep[sep] + 1;
            Print("SEP ", [FAMORD, id], " nh=", nh, " ord(al)=", Order(al), " o(d)=", o, " stage=", sep, " match=", sc,
                  "/", Length(iM), " region=", region, " M1=", iM[sep], " N=", iN[sep], "\n");
            continue;
          fi;
          stats.invmatch := stats.invmatch + 1;
          Print("INVMATCH ", [FAMORD, id], " nh=", nh, " region=", region, " al=", al, " d=", d, " A4=", imgsH, "\n");
          if (Size(N) <= 256 and IdGroup(N) = IdGroup(M1)) or (Size(N) > 256 and IsomorphismGroups(M1, N) <> fail) then
            stats.iso := stats.iso + 1;
            Print("WITNESS ", [FAMORD, id], " nh=", nh, " al=", al, " d=", d, " A4=", imgsH, "\n");
          else
            Print("NONISO ", [FAMORD, id], " nh=", nh, "\n");
          fi;
        od;
      od;
    od;
    Print("DONE ", [FAMORD, id], " |Aut|=", Size(A), " nh=", nh, " stats=", stats, "\n");
  od;
  Print("FINAL ", stats, "\n");
end;;
Run();
QUIT;



# Candidate: moved-kernel nonsplit family, D = SmallGroup(64,197), action number 23 (best 6/9 near-miss of moved2.g).
LoadPackage("smallgrp");;
A4 := AlternatingGroup(4);;
stats := rec(D := 0, acts := 0, built := 0, invmatch := 0, iso := 0, sep := List([1..10], i -> 0), best := 0);;
AUTCAP := 10^7;;
BuildM2 := function(FAMORD, FAMIDS, TARGET)
  local id, D, A, ha, phi, U, Z, al, inn, d0, ZD, dl, d, o, H, zH, emb2, bH, cH, gensH, imgsH, hom, S, e1, e2, Dp,
        w, Ps, nat, P, N, M1, iM, iN, sep, nh, region, PD, Nd, M1d, alcl, sc, iso, f, zS, bS, cS;
  for id in FAMIDS do
    D := SmallGroup(FAMORD, id);
    if IsAbelian(D) then continue; fi;
    A := AutomorphismGroup(D);
    if Size(A) mod 3 <> 0 or Size(A) > AUTCAP then continue; fi;
    stats.D := stats.D + 1;
    ha := Filtered(AllHomomorphismClasses(A4, A), f -> Size(Image(f)) = 12);
    ZD := Centre(D);
    nh := 0;
    for phi in ha do
      U := Image(phi);
      Z := Centralizer(A, U);
      alcl := List(ConjugacyClasses(Z), Representative);
      for al in alcl do
        if not (8 mod Order(al) = 0) then continue; fi;
        if not IsInnerAutomorphism(al^4) then continue; fi;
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
          if nh = TARGET then return [P, M1, N]; fi;
        od;
      od;
    od;
    Print("DONE ", [FAMORD, id], " |Aut|=", Size(A), " nh=", nh, " stats=", stats, "\n");
  od;
  Print("FINAL ", stats, "\n");
end;;


Candidate := function() return BuildM2(64, [197], 23)[1]; end;


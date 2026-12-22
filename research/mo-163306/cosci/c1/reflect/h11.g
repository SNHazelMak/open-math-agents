# H11: isomorphic overgroup triples -> outer actions conjugate in Out(N)? Run in mo-163306.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
res := rec(trip:=0, cz:=0, conjAll:=0, nonconj:=0, nonconjCZ:=0, ex:=[], exCZ:=[]);;
H11 := function(n)
  local i, P, tt, tr, G, N, A, inn, hom, O, xs, os, ok, cz;
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, i);
    if Length(AbelianInvariants(P)) < 2 then continue; fi;
    tt := EvTriples(P);
    for tr in tt[2] do
      G := tt[1]{tr[2]};
      if Length(Set(G, AbelianInvariants)) > 1 then continue; fi;
      if Length(Set(G, IdGroup)) > 1 then continue; fi;
      res.trip := res.trip + 1;
      N := tr[1];
      cz := Centralizer(P, N) = Centre(N);
      if cz then res.cz := res.cz + 1; fi;
      A := AutomorphismGroup(N);
      inn := InnerAutomorphismsAutomorphismGroup(A);
      hom := NaturalHomomorphismByNormalSubgroup(A, inn);
      O := Image(hom);
      xs := List(G, g -> First(GeneratorsOfGroup(g), x -> not x in N));
      os := List(xs, x -> Image(hom, ConjugatorAutomorphism(N, x)));
      ok := IsConjugate(O, os[1], os[2]) and IsConjugate(O, os[1], os[3]);
      if ok then res.conjAll := res.conjAll + 1;
      else
        res.nonconj := res.nonconj + 1;
        if Length(res.ex) < 4 then Add(res.ex, [n, i, IdGroup(N), List(os, Order), cz]); fi;
        if cz then res.nonconjCZ := res.nonconjCZ + 1; if Length(res.exCZ) < 4 then Add(res.exCZ, [n, i, IdGroup(N), List(os, Order)]); fi; fi;
      fi;
    od;
  od;
  Print("H11 through order ", n, " ", res, "\n");
end;;
for n in [16, 32, 64] do H11(n); od;
QUIT;

# Referee test: representation lemma of H1.3.
# If XX has no irreducible of degree 4 and |XX' : R_2(XX)| > 8, then XX/R_2(XX) has a unique abelian maximal subgroup.
# Also record the largest |Q'| among quotients Q = XX/R_2 (no degree 4) with no abelian maximal (lemma: <= 8).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
checked := 0;; big := 0;; bad := 0;; maxNoAb := 0;;
for n in [16, 32, 64, 128] do
  for i in [1..NumberSmallGroups(n)] do
    XX := SmallGroup(n, i);
    if IsAbelian(XX) then continue; fi;
    tbl := CharacterTable(XX); irr := Irr(tbl);
    if ForAny(irr, XX -> XX[1] = 4) then continue; fi;
    checked := checked + 1;
    R2 := Intersection(List(Filtered(irr, XX -> XX[1] <= 2), XX -> KernelOfCharacter(XX)));
    q := NaturalHomomorphismByNormalSubgroup(XX, R2); Q := Image(q);
    fq := Size(DerivedSubgroup(Q));
    if IsAbelian(Q) then continue; fi;
    nab := Number(MaximalSubgroups(Q), IsAbelian);
    if nab = 0 then maxNoAb := Maximum(maxNoAb, fq); fi;
    if fq > 8 then
      big := big + 1;
      if nab <> 1 then bad := bad + 1; Print("BAD ", [n, i], " |Q'|=", fq, " #abelian maximals=", nab, "\n"); fi;
    fi;
  od;
  Print("order ", n, " no-deg4 groups ", checked, " with |XX':R2|>8: ", big, " bad ", bad, " max|Q'| without abelian maximal ", maxNoAb, "\n");
od;
Print("DONE replemma bad=", bad, "\n");

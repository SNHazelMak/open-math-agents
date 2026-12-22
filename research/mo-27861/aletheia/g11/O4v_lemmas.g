# Independent counter-checks for Lemma S, Lemma Z, (S'). Does not overwrite O4_check*.out.
OUT := "O4v_lemmas.out";;
PrintTo(OUT, "");
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
badS := [];; nS := 0;; nSplit := 0;;
for n in [2 .. 64] do
  for i in [1 .. NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    ZG := Centre(G);
    if IsTrivial(ZG) then continue; fi;
    A := AutomorphismGroup(G);
    if Size(A) > 10^7 then continue; fi;
    nS := nS + 1;
    piZ := Set(Factors(Size(ZG)));
    allowed := Union(piZ, Union(List(piZ, s -> Filtered(Set(Factors(s - 1)), x -> x > 1))));
    piA := Filtered(Set(Factors(Size(Centre(A)))), x -> x > 1);
    if not IsSubset(allowed, Difference(piA, piZ)) then
      Add(badS, [n, i, "S'", Difference(piA, piZ)]);
    fi;
    for r in Difference(piA, piZ) do
      nSplit := nSplit + 1;
      alpha := First(Elements(Centre(A)), x -> Order(x) = r);
      Cset := Filtered(Elements(ZG), z -> Image(alpha, z) = z);
      Eset := Set(List(Elements(ZG), z -> z^-1 * Image(alpha, z)));
      Nset := Filtered(Elements(G), g -> g^-1 * Image(alpha, g) in Cset);
      cz := Subgroup(G, Cset);
      ez := Subgroup(G, Eset);
      nn := Subgroup(G, Nset);
      # set-level checks the generator's script does not make
      closed := ForAll(Nset, g -> ForAll(Nset, h -> g * h in Nset));
      gensOK := Size(nn) = Length(Set(Nset));
      primesE := Filtered(Set(Factors(Size(ez))), x -> x > 1);
      rdiv := ForAll(primesE, s -> (s - 1) mod r = 0);
      # restriction injective into Aut N x Aut E: orders and both factors invariant
      preserves := ForAll(GeneratorsOfGroup(A), beta ->
                    ForAll(GeneratorsOfGroup(nn), g -> Image(beta, g) in nn) and
                    ForAll(GeneratorsOfGroup(ez), g -> Image(beta, g) in ez));
      ok := closed and gensOK and IsTrivial(Intersection(nn, ez)) and Size(nn) * Size(ez) = n
            and Centre(nn) = cz and Gcd(Size(ez), Size(cz)) = 1
            and HomOrd(AbelianInvariants(nn), AbelianInvariants(ez)) = 1
            and ForAll(Elements(ez), e -> e = One(G) or Image(alpha, e) <> e)
            and Size(A) = Size(AutomorphismGroup(nn)) * Size(AutomorphismGroup(ez))
            and rdiv and not IsTrivial(ez) and preserves;
      if not ok then
        Add(badS, [n, i, "split", r, closed, gensOK, rdiv, preserves, Size(ez)]);
      fi;
    od;
  od;
od;
AppendTo(OUT, "Lemma S orders<=64 groups ", nS, " splittings ", nSplit, " failures ", badS, "\n");

badZ := [];; nZ := 0;; nElt := 0;;
for s in Filtered([2 .. 128], IsPrime) do
  for e in [1 .. LogInt(128, s)] do
    for inv in Partitions(e) do
      Ab := AbelianGroup(List(inv, k -> s^k));
      Aut := AutomorphismGroup(Ab);
      if Size(Aut) > 10^7 then continue; fi;
      nZ := nZ + 1;
      ZA := Centre(Aut);
      for alpha in Elements(ZA) do
        if alpha = One(ZA) then continue; fi;
        r := Order(alpha);
        if r = 1 or IsPrime(r) = false then continue; fi;
        if r = s then continue; fi;
        nElt := nElt + 1;
        fp := Number(Elements(Ab), x -> Image(alpha, x) = x);
        if fp <> 1 or (s - 1) mod r <> 0 then
          Add(badZ, [s, inv, r, fp]);
        fi;
      od;
    od;
  od;
od;
AppendTo(OUT, "Lemma Z order<=128 groups ", nZ, " prime-order central elts ", nElt,
         " failures ", badZ, "\n");

# (2a) valuation identity for odd prime powers
badV := [];;
for p in Filtered([3, 5, 7, 11, 13], IsPrime) do
  for a in [1 .. 6] do
    if p^a > 300 then break; fi;
    Uord := Phi(p^a);
    autU := Phi(Uord);
    vp := 0;; x := autU;;
    while x mod p = 0 do vp := vp + 1; x := x / p; od;
    expect := Maximum(a - 2, 0);
    if vp <> expect or a <= expect then Add(badV, [p, a, vp, expect, autU]); fi;
  od;
od;
AppendTo(OUT, "valuation bound failures ", badV, "\n");
AppendTo(OUT, "DONE\n");
QUIT;

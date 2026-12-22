# Independent re-check of Lemma S, Lemma Z, (I), and structural claims.
Run := function()
  local OUT, HomOrd, badS, nS, nSplit, nSkip, n, i, G, ZG, A, piZ, allowed, piA,
        r, alpha, Cset, Eset, Nset, cz, ez, nn, primesE, split, preserves, beta,
        ok, badZ, nZ, nElt, s, e, inv, Ab, Aut, ZA, fp, badI, nI, P, zp, derived,
        gen, closed, qq, hh, nat, z2, ia, aut, badC, p, a, U, badE, d, z, Explicit,
        gl;
  OUT := "O4v2_lemmas.out";;
  PrintTo(OUT, "");
  HomOrd := function(aa, bb)
    local x, y, rr;
    rr := 1;
    for x in aa do for y in bb do rr := rr * Gcd(x, y); od; od;
    return rr;
  end;
  badS := [];; nS := 0;; nSplit := 0;; nSkip := 0;;
  for n in [2 .. 36] do
    for i in [1 .. NrSmallGroups(n)] do
      G := SmallGroup(n, i);
      ZG := Centre(G);
      if IsTrivial(ZG) then continue; fi;
      A := AutomorphismGroup(G);
      if Size(A) > 10^7 then nSkip := nSkip + 1; continue; fi;
      nS := nS + 1;
      piZ := Filtered(Set(Factors(Size(ZG))), x -> x > 1);
      allowed := Union(piZ, Union(List(piZ, sp -> Filtered(Set(Factors(sp - 1)), x -> x > 1))));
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
        primesE := Filtered(Set(Factors(Size(ez))), x -> x > 1);
        split := ForAll(Elements(G), g -> ForAny(Elements(nn), x -> ForAny(Elements(ez), y -> x * y = g)));
        preserves := true;
        for beta in GeneratorsOfGroup(A) do
          if not ForAll(GeneratorsOfGroup(nn), g -> Image(beta, g) in nn) then preserves := false; fi;
          if not ForAll(GeneratorsOfGroup(ez), g -> Image(beta, g) in ez) then preserves := false; fi;
        od;
        ok := IsNormal(G, nn) and IsTrivial(Intersection(nn, ez)) and Size(nn) * Size(ez) = n
              and Centre(nn) = cz and Gcd(Size(ez), Size(cz)) = 1
              and HomOrd(AbelianInvariants(nn), AbelianInvariants(ez)) = 1
              and HomOrd(AbelianInvariants(ez), AbelianInvariants(cz)) = 1
              and ForAll(Elements(ez), el -> el = One(G) or Image(alpha, el) <> el)
              and not IsTrivial(ez)
              and Size(A) = Size(AutomorphismGroup(nn)) * Size(AutomorphismGroup(ez))
              and ForAll(primesE, ss -> (ss - 1) mod r = 0)
              and split and preserves
              and ForAll(Nset, g -> ForAll(Nset, h -> g * h in Nset));
        if not ok then Add(badS, [n, i, "split", r, Size(ez)]); fi;
      od;
    od;
  od;
  AppendTo(OUT, "Lemma S orders<=36 groups ", nS, " skipped ", nSkip, " splittings ", nSplit,
           " failures ", badS, "\n");

  badZ := [];; nZ := 0;; nElt := 0;;
  for s in Filtered([2 .. 81], IsPrime) do
    for e in [1 .. LogInt(81, s)] do
      for inv in Partitions(e) do
        Ab := AbelianGroup(List(inv, k -> s^k));
        Aut := AutomorphismGroup(Ab);
        nZ := nZ + 1;
        ZA := Centre(Aut);
        for alpha in Elements(ZA) do
          if not IsPrime(Order(alpha)) then continue; fi;
          r := Order(alpha);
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
  AppendTo(OUT, "Lemma Z order<=81 groups ", nZ, " prime-order central elts ", nElt,
           " failures ", badZ, "\n");

  badI := [];; nI := 0;;
  for n in [2 .. 32] do
    for i in [1 .. NrSmallGroups(n)] do
      P := SmallGroup(n, i);
      nI := nI + 1;
      zp := Centre(P);
      derived := DerivedSubgroup(P);
      gen := Subgroup(P, Concatenation(GeneratorsOfGroup(derived), GeneratorsOfGroup(zp)));
      closed := ClosureGroup(derived, zp);
      if gen <> closed then Add(badI, [n, i, "ClosureGroup", Size(gen), Size(closed)]); fi;
      qq := P / gen;
      hh := HomOrd(AbelianInvariants(qq), AbelianInvariants(zp));
      nat := NaturalHomomorphismByNormalSubgroup(P, zp);
      z2 := PreImage(nat, Centre(Image(nat)));
      ia := Size(P) * hh / Size(z2);
      aut := Size(AutomorphismGroup(P));
      if not (IsInt(ia) and aut mod ia = 0) then
        Add(badI, [n, i, ia, aut]);
      fi;
    od;
  od;
  AppendTo(OUT, "test I orders<=32 groups ", nI, " ClosureGroup-or-divisibility failures ", badI, "\n");

  badC := [];;
  for p in [2, 3, 5, 7, 11, 13] do
    gl := GL(2, p);
    z := Size(Centre(gl));
    if z <> p - 1 then Add(badC, ["GL", p, z]); fi;
  od;
  for p in [3, 5, 7, 11] do
    for a in [1 .. 4] do
      if p^a > 500 then break; fi;
      U := AutomorphismGroup(CyclicGroup(p^a));
      if not IsCyclic(U) or not IsAbelian(U) or Size(U) <> Phi(p^a) then
        Add(badC, ["U", p, a, Size(U), IsCyclic(U)]);
      fi;
    od;
  od;
  AppendTo(OUT, "structural failures ", badC, "\n");

  Explicit := function(GG, tag)
    local AA, ZAA, rr, al, ZZ, Cs, Es, Ns, NN, EE, CC, ps;
    AA := AutomorphismGroup(GG);
    ZAA := Centre(AA);
    ZZ := Centre(GG);
    rr := First(Difference(Filtered(Set(Factors(Size(ZAA))), x -> x > 1),
                           Filtered(Set(Factors(Size(ZZ))), x -> x > 1)), x -> true);
    if rr = fail then
      AppendTo(OUT, tag, " no outside prime |Z| ", Size(ZZ), " |ZAut| ", Size(ZAA), "\n");
      return;
    fi;
    al := First(Elements(ZAA), x -> Order(x) = rr);
    Cs := Filtered(Elements(ZZ), z -> Image(al, z) = z);
    Es := Set(List(Elements(ZZ), z -> z^-1 * Image(al, z)));
    Ns := Filtered(Elements(GG), g -> g^-1 * Image(al, g) in Cs);
    NN := Subgroup(GG, Ns);
    EE := Subgroup(GG, Es);
    CC := Subgroup(GG, Cs);
    ps := Filtered(Set(Factors(Size(EE))), x -> x > 1);
    AppendTo(OUT, tag, " r ", rr, " |E| ", Size(EE), " |N| ", Size(NN),
             " ZN=C ", Centre(NN) = CC, " coprime ", Gcd(Size(EE), Size(CC)) = 1,
             " AutSplit ", Size(AA) = Size(AutomorphismGroup(NN)) * Size(AutomorphismGroup(EE)),
             " r|s-1 ", ForAll(ps, ss -> (ss - 1) mod rr = 0), "\n");
  end;
  Explicit(CyclicGroup(15), "C15");
  Explicit(DirectProduct(CyclicGroup(3), SymmetricGroup(3)), "C3xS3");
  Explicit(DirectProduct(CyclicGroup(7), CyclicGroup(3)), "C7xC3");
  Explicit(AbelianGroup([3, 3]), "C3^2");
  badE := [];;
  for p in [2, 3, 5] do
    for d in [1 .. 5] do
      if p^d > 64 then break; fi;
      z := Size(Centre(GL(d, p)));
      if z <> p - 1 then Add(badE, [p, d, z]); fi;
    od;
  od;
  AppendTo(OUT, "GL(d,p) centre vs p-1 failures ", badE, "\n");
  AppendTo(OUT, "DONE\n");
end;
Run();
QUIT;

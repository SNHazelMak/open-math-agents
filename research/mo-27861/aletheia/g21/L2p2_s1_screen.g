Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

L2p2Check := function(ok, p, msg)
  if not ok then
    ScreenFail(Concatenation(String(IdGroup(p)), " ", msg));
  fi;
end;;

# Use actual automorphisms for the action and PC coordinates for subgroup tests.
L2p2Actions := function(p, a, z, e, dp, wexp)
  local iso, b, pi, q, qbasis, zbasis, gens, elts, twists, factors,
        i, y, m, values, psi, twist, t, inn, powers, omega, c, alpha,
        diff, f, beta, k, count;
  iso := IsomorphismPcGroup(a);
  b := Image(iso);
  pi := NaturalHomomorphismByNormalSubgroup(p, z);
  q := Image(pi);
  qbasis := IndependentGeneratorsOfAbelianGroup(q);
  zbasis := IndependentGeneratorsOfAbelianGroup(z);
  gens := GeneratorsOfGroup(p);
  elts := AsList(p);
  twists := [];
  factors := [];
  # Each pair of cyclic summands supplies a generator of one Hom factor.
  for i in [1..Length(qbasis)] do
    for y in zbasis do
      m := Gcd(Order(qbasis[i]), Order(y));
      Add(factors, m);
      values := List(qbasis, x -> One(z));
      values[i] := y^(Order(y)/m);
      psi := GroupHomomorphismByImages(q, z, qbasis, values);
      L2p2Check(psi <> fail, p, "Hom generator");
      twist := GroupHomomorphismByImages(p, p, gens,
        List(gens, x -> x * Image(psi, Image(pi, x))));
      L2p2Check(twist <> fail and IsBijective(twist) and twist in a,
        p, "twist not automorphism");
      Add(twists, Image(iso, twist));
    od;
  od;
  t := Subgroup(b, twists);
  inn := Image(iso, InnerAutomorphismsAutomorphismGroup(a));
  L2p2Check(IsAbelian(t) and IsNormal(b, t) and IsSubgroup(t, inn)
    and SortedList(AbelianInvariants(t)) = SortedList(factors),
    p, "T0 structure, normality or Inn containment");

  omega := Filtered(AsList(z), x -> x^wexp = One(p));
  powers := Subgroup(p, Concatenation(GeneratorsOfGroup(dp),
    List(elts, x -> x^e)));
  count := 0;
  for c in AsList(Center(b)) do
    alpha := PreImagesRepresentative(iso, c);
    diff := x -> x^-1 * Image(alpha, x);
    L2p2Check(ForAll(elts, x -> diff(x) in z), p, "noncentral difference");
    f := GroupHomomorphismByImages(p, z, gens, List(gens, diff));
    L2p2Check(f <> fail and ForAll(elts, x -> Image(f, x) = diff(x)),
      p, "difference not homomorphic");
    L2p2Check(IsTrivial(Image(f, dp)) and ForAll(omega, x -> diff(x) = One(p)),
      p, "difference on derived or Omega");
    for beta in GeneratorsOfGroup(a) do
      L2p2Check(ForAll(gens, x -> diff(Image(beta, x)) = Image(beta, diff(x))),
        p, "equivariance");
    od;
    if wexp = e then
      L2p2Check(IsTrivial(Image(f, z)) and Order(c) = Exponent(Image(f))
        and ForAll(elts, x -> diff(x)^2 in powers), p, "full-exponent case");
      for k in [1..Order(c)] do
        L2p2Check(ForAll(gens, x -> Image(alpha^k, x) = x * diff(x)^k),
          p, "central automorphism powers");
      od;
    fi;
    count := count + 1;
  od;
  if wexp = e and e >= 4 and Exponent(Center(b)) = e then
    L2p2Check(ForAny(AsList(z), x -> Order(x) = e and x^2 <> One(p)
      and x^2 in powers), p, "missing square witness");
    Print("square witness verified for ", IdGroup(p), "\n");
    return [count, 1];
  fi;
  return [count, 0];
end;;

L2p2Run := function()
  local id, p, a, b, n, z, e, dp, wexp, phi, rank, product, tested, actions,
        split, stem, small, s, r;
  for id in [[16,8], [32,9], [64,6]] do
    p := SmallGroup(id[1], id[2]);
    b := AutSucc(p);
    L2p2Check(NilpotencyClassOfGroup(p) = 3 and IsPGroup(b) and IsEvenInt(Size(b))
      and NilpotencyClassOfGroup(b) = 2, p, "class drop");
  od;
  product := DirectProduct(DihedralGroup(8), CyclicGroup(2));
  tested := 0;
  actions := [0,0];
  split := 0;
  stem := 0;
  small := 0;
  for n in [8,16,32,64,128] do
    for p in AllSmallGroups(n) do
      if NilpotencyClassOfGroup(p) <> 2 then continue; fi;
      z := Center(p);
      e := Exponent(z);
      if e = 2 and Size(z) > 4 and n > 32 then continue; fi;
      a := AutomorphismGroup(p);
      if not IsPGroup(a) or IsOddInt(Size(a)) then continue; fi;
      dp := DerivedSubgroup(p);
      wexp := Exponent(dp);
      L2p2Check(Exponent(p/z) = wexp, p, "commutator exponent");
      # Only local implications: these small groups need not be periodic.
      if Size(z) = 2 then
        small := small + 1;
        L2p2Check(dp = z and FrattiniSubgroup(p) = z and IdGroup(p) = [8,3]
          and IdGroup(AutSucc(p)) = IdGroup(p), p, "extraspecial exclusion");
      elif Size(z) = 4 and e = 2 then
        phi := FrattiniSubgroup(p);
        if not IsSubgroup(phi, z) then
          split := split + 1;
          L2p2Check(IdGroup(p) = IdGroup(product), p, "split exclusion");
        else
          stem := stem + 1;
          rank := Length(MinimalGeneratingSet(p));
          L2p2Check(z = phi and wexp = 2 and n = 2^(rank+2),
            p, "elementary center in Frattini");
        fi;
      fi;
      if n <= 32 or (e >= 4 and wexp = e) or IdGroup(p) = [128,130] then
        actions := actions + L2p2Actions(p, a, z, e, dp, wexp);
      fi;
      if e >= 4 then
        b := AutSucc(p);
        s := Exponent(Center(b));
        r := Exponent(b/DerivedSubgroup(b));
        tested := tested + 1;
        L2p2Check(Minimum(s, r) < e, p,
          Concatenation("exponents [E, center, abelianization] = ", String([e,s,r])));
      fi;
    od;
  od;
  Print("E>=4 cases: ", tested, "; central actions and square cases: ", actions,
    "; extraspecial, split, stem: ", [small,split,stem], "\n");
  if Minimum([tested, actions[1], actions[2], small, split, stem]) = 0 then
    ScreenFail("missing coverage");
  fi;
  ScreenPass();
end;;
L2p2Run();

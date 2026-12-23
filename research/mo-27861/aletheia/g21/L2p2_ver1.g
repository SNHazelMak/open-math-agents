Read("../screenlib.g");;
ScreenSelfTest();

L2p2Verify := function()
  local p, a, b, z, e, d, iso, n, j, c, t, s, r, eq, tested, elementary,
        low, h, u, omega, alpha, f, x, im, squares, trials, witness, id,
        first, second, candidates, ep;
  first := AutSucc(CyclicGroup(16));
  second := AutSucc(first);
  Print("C16 successors: ", SafeId(first), " ", SafeId(second), "\n");
  if not IsAbelian(first) or IsAbelian(second) or not IsPGroup(second) then
    ScreenFail("C16 control");
  fi;
  tested := 0; elementary := 0; eq := []; low := 0;
  for n in [8,16,32,64,128] do
    for j in [1..NrSmallGroups(n)] do
      p := SmallGroup(n,j);
      c := NilpotencyClassOfGroup(p);
      if c <> 2 and not (c = 3 and (n < 128 or j <= 497)) then continue; fi;
      a := AutomorphismGroup(p);
      if not IsPGroup(a) or IsOddInt(Size(a)) then continue; fi;
      if c = 3 then
        if NilpotencyClassOfGroup(Image(IsomorphismPcGroup(a))) = 2 then
          low := low + 1;
        fi;
        continue;
      fi;
      tested := tested + 1;
      z := Centre(p); e := Exponent(z); d := DerivedSubgroup(p);
      if Exponent(p/z) <> Exponent(d) then ScreenFail("commutator exponent"); fi;
      if e = 2 then
        elementary := elementary + 1;
        if Size(z) <= 4 and z <> FrattiniSubgroup(p) and [n,j] <> [16,11] then
          ScreenFail("small centre");
        fi;
        continue;
      fi;
      b := Image(IsomorphismPcGroup(a));
      s := Exponent(Centre(b));
      r := Maximum(AbelianInvariants(b));
      if Minimum(s,r) >= e then ScreenFail("no exponent drop"); fi;
      if s = e then Add(eq,[n,j,e,r]); fi;
    od;
    Print(n, ": class two ", tested, ", elementary ", elementary, ", class drops ", low, "\n");
  od;
  Print("Equal above E=2: ", eq, "\n");
  if [tested,elementary,low] <> [865,655,252] then ScreenFail("counts"); fi;
  candidates := List(eq, t -> SmallGroup(t[1],t[2]));
  Add(candidates, DirectProduct(SmallGroup(64,28),CyclicGroup(4)));
  Add(candidates, DirectProduct(SmallGroup(64,28),CyclicGroup(8)));
  for p in candidates do
    z := Centre(p); e := Exponent(z); d := DerivedSubgroup(p);
    ep := Exponent(d);
    omega := Filtered(AsList(z), x -> x^ep = One(p));
    h := NaturalHomomorphismByNormalSubgroup(p,d);
    u := Image(h);
    squares := Subgroup(u,List(GeneratorsOfGroup(u),x -> x^e));
    a := AutomorphismGroup(p);
    if not IsSolvableGroup(a) then ScreenFail("unexpected nonsolvable Aut"); fi;
    iso := IsomorphismPcGroup(a);
    trials := 0; witness := false;
    for t in AsList(Centre(Image(iso))) do
      alpha := PreImagesRepresentative(iso,t);
      f := x -> x^-1 * Image(alpha,x);
      im := Set(AsList(p),f);
      if not ForAll(im,x -> x in z) or not ForAll(omega,x -> f(x) = One(p)) then
        ScreenFail("displacement");
      fi;
      if ep = e then
        if Order(t) <> Maximum(List(im,Order)) or
           not ForAll(im, x -> Image(h,x^2) in squares) then
          ScreenFail("square modulo derived");
        fi;
        if Order(t) = e then witness := true; fi;
      fi;
      trials := trials + 1;
    od;
    if ep = e and Exponent(Centre(Image(iso))) = e and not witness then
      ScreenFail("square witness");
    fi;
    Print(SafeId(p), ": [E,exp D,actions,witness] = ", [e,ep,trials,witness], "\n");
  od;
  ScreenPass();
end;;
L2p2Verify();

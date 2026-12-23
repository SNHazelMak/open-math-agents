Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# For each cyclic factor of the source count its possible generator images.
S2HomCount := function(source, target)
  local orders;
  orders := List(Elements(target), Order);
  return Product(AbelianInvariants(source), m -> Number(orders, t -> m mod t = 0));
end;;

S2Run := function()
  local cases, size, p, id, check, z, r, zr, phi, d, e, q, z2, b, ab, u,
        w, common, wd, a, inn, outer, central, uz, wz, maps, powers, succ,
        n, j, bigN, contained, smallExp, split2, splitHigher, index2, sharp;
  cases := [];
  for size in [8,16,32,64] do
    Append(cases, AllSmallGroups(size, IsAbelian, false));
  od;
  Append(cases, List([742,749,763,782,785,853,912,913,922,944,955,962],
                     i -> SmallGroup(128,i)));
  Add(cases, SmallGroup(256,3000));
  contained := 0; smallExp := 0; split2 := 0; splitHigher := 0;
  index2 := 0; sharp := 0;
  check := function(ok, reason)
    if not ok then ScreenFail(Concatenation(String(id), ": ", reason)); fi;
  end;
  for p in cases do
    id := IdGroup(p);
    z := Center(p);
    r := DerivedSubgroup(p);
    zr := ClosureGroup(z,r);
    phi := FrattiniSubgroup(p);
    d := RankPGroup(p);
    e := Exponent(z);
    q := NaturalHomomorphismByNormalSubgroup(p,z);
    z2 := PreImage(q,Center(Image(q)));
    b := Index(z2,z);
    ab := NaturalHomomorphismByNormalSubgroup(p,r);
    u := Image(ab);
    w := p/zr;
    common := Intersection(z,r);
    wd := S2HomCount(w,common);
    check(b <= wd, "second centre exceeds Hom(W,D)");
    a := AutomorphismGroup(p);
    inn := InnerAutomorphismsAutomorphismGroup(a);
    outer := Index(a,inn);
    if not IsSubgroup(phi,z) then
      if IsElementaryAbelian(z) then split2 := split2+1;
      else splitHigher := splitHigher+1; fi;
      check(outer >= 4, "small Out with centre outside Frattini subgroup");
      continue;
    fi;
    contained := contained+1;
    # Commuting with every conjugation is equivalent to acting trivially mod Z.
    central := Size(Centralizer(a,inn));
    uz := S2HomCount(u,z);
    check(central = uz, "central automorphism count differs from Hom(U,Z)");
    check(outer*b >= uz, "Out times second-centre index too small");
    if Exponent(u) >= e then
      check(uz >= Size(z)*2^(d-1), "strong Hom(U,Z) bound");
    else
      smallExp := smallExp+1;
    fi;
    if outer <> 2 then continue; fi;
    index2 := index2+1;
    check(ForAll(GeneratorsOfGroup(a), f ->
          ForAll(Elements(z), x -> Image(f,x) = x)), "centre moved by Aut");
    maps := AllHomomorphisms(u,z);
    wz := Length(AllHomomorphisms(w,z));
    check(Length(maps) = uz and uz = wz and
          ForAll(maps,f -> Size(Image(f,Image(ab,z))) = 1),
          "Hom(U,Z) does not factor through W");
    powers := Subgroup(p,List(Elements(p),x -> x^e));
    check(IsSubgroup(ClosureGroup(powers,r),zr), "ZP' not in P^E P'");
    check(wz <= 2*b and 2*b <= 2*wd, "index-two Hom bounds");
    succ := AutSucc(p);
    check(Size(succ) = Size(a), "successor size mismatch");
    if Exponent(u) >= e then
      check(b >= Size(z)*2^(d-1), "index-two strong second-centre bound");
      if b = Size(z)*2^(d-2) then sharp := sharp+1; fi;
    fi;
    # Test the numerical edge conditions even without demanding a return orbit.
    n := LogInt(Size(z),2); j := LogInt(b,2); bigN := LogInt(Size(succ),2);
    Print("Out=2 ", id, " -> ", SafeId(succ), " [n,u,d,N]=", [n,j,d,bigN], "\n");
    check(Index(z,common) <= 2, "edge centre index");
    check(2*Exponent(common) >= e, "edge intersection exponent");
    check(j >= n+d-2, "edge second-centre rank inequality");
    check(n <= bigN-d+1, "edge successor order inequality");
  od;
  Print("cases=",Length(cases)," contained=",contained," exp U < E=",smallExp,
        " outside (elementary,other)=",[split2,splitHigher],
        " Out=2=",index2," tight=",sharp,"\n");
  if Minimum([contained,smallExp,split2,splitHigher,index2,sharp]) = 0 then
    ScreenFail("missing boundary case");
  fi;
end;;
S2Run();
ScreenPass();

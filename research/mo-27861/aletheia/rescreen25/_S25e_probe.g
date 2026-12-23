# Independent probe for S25e. Not a screen.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;

CheckOne := function(G)
  local p, Z, Phi, AG, gens, ZA, alpha, g, z, d, im, okc, okphi, okz, okhom, okexp, nfail, elts, i, dg, dh, dgh;
  p := PrimePGroup(G);
  Z := Center(G);
  Phi := FrattiniSubgroup(G);
  AG := AutomorphismGroup(G);
  # trusted abstract copy
  if Size(AutSucc(G)) <> Size(AG) then
    return rec(bad := "autsucc-size", id := IdGroup(G));
  fi;
  ZA := Center(AG);
  gens := GeneratorsOfGroup(G);
  nfail := rec(central := 0, onPhi := 0, onZ := 0, hom := 0, exp := 0, nalpha := Size(ZA), id := IdGroup(G), r := LogInt(Size(Z), p), elab := IsElementaryAbelian(Z));
  elts := Elements(ZA);
  for alpha in elts do
    okc := true; okphi := true; okz := true; okhom := true; okexp := true;
    im := [];
    for g in gens do
      d := g^-1 * Image(alpha, g);
      if not d in Z then okc := false; fi;
      if not d in Phi then okphi := false; fi;
      if d^p <> One(G) then okexp := false; fi;
      Add(im, d);
    od;
    for z in GeneratorsOfGroup(Z) do
      if Image(alpha, z) <> z then okz := false; fi;
    od;
    # homomorphism on generators is not enough; check all pairs of a small generating set
    # and also a few random products via the pcgs if central so far
    if okc then
      for g in gens do
        for z in gens do
          dg := g^-1 * Image(alpha, g);
          dh := z^-1 * Image(alpha, z);
          dgh := (g*z)^-1 * Image(alpha, g*z);
          if dgh <> dg * dh then okhom := false; fi;
        od;
      od;
      # full check on a pcgs-word sample: all elements if |G|<=128, else pcgs products
      if Size(G) <= 256 then
        for g in G do
          d := g^-1 * Image(alpha, g);
          if not d in Z then okc := false; fi;
          if not d in Phi then okphi := false; fi;
          if d^p <> One(G) then okexp := false; fi;
          if Image(alpha, g) <> g * d then okc := false; fi;
        od;
        # homomorphism on all of G is expensive; check on Pcgs and all pairs of elements of a transversal of Phi if small
        if Size(G) <= 81 then
          for g in G do
            for z in gens do
              dg := g^-1 * Image(alpha, g);
              dh := z^-1 * Image(alpha, z);
              dgh := (g*z)^-1 * Image(alpha, g*z);
              if dgh <> dg * dh then okhom := false; fi;
            od;
          od;
        fi;
      fi;
    fi;
    if not okc then nfail.central := nfail.central + 1; fi;
    if not okphi then nfail.onPhi := nfail.onPhi + 1; fi;
    if not okz then nfail.onZ := nfail.onZ + 1; fi;
    if not okhom then nfail.hom := nfail.hom + 1; fi;
    if not okexp then nfail.exp := nfail.exp + 1; fi;
  od;
  return nfail;
end;

ProbeOrder := function(n, onlyElab)
  local gs, G, t0, recs, r, bad;
  Print("ORDER ", n, "\n");
  t0 := Runtime();
  gs := AllSmallGroups(Size, n, IsAbelian, false);
  Print("  nonabelian ", Length(gs), " in ", Runtime()-t0, " ms\n");
  bad := [];
  for G in gs do
    if onlyElab and not IsElementaryAbelian(Center(G)) then continue; fi;
    r := CheckOne(G);
    if IsBound(r.bad) or r.central > 0 or r.onPhi > 0 or r.onZ > 0 or r.hom > 0 or r.exp > 0 then
      Add(bad, r);
      Print("  FAIL ", r, "\n");
    fi;
  od;
  Print("  checked-filter done, fails ", Length(bad), " time ", Runtime()-t0, " ms\n");
end;

ProbeOrder(16, true);
ProbeOrder(32, true);
ProbeOrder(81, true);
# also drop elementary abelian hypothesis on order 16 and 32
Print("DROP HYP\n");
ProbeOrder(16, false);
ProbeOrder(32, false);
QUIT_GAP(0);

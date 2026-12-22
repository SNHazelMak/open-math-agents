Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# False variant of claim P2: the exponent bound is tightened by one,
# hs <= n + u - 2 instead of the claimed hs <= n + u - 1.
# D8 = SmallGroup(8,3) meets the hypotheses and has hs = n + u - 1, so this fails.
DELTA := 2;

Z2Of := function(G)
  local ucs, cent;
  cent := Center(G);
  ucs := UpperCentralSeriesOfGroup(G);
  if Length(ucs) = 1 then
    if Size(cent) <> 1 then ScreenFail("ucs too short"); fi;
    return ucs[1];
  fi;
  if Size(ucs[Length(ucs) - 1]) <> Size(cent) then
    ScreenFail("ucs does not list Z");
  fi;
  if Length(ucs) < 3 then
    return ucs[1];
  fi;
  return ucs[Length(ucs) - 2];
end;

PExps := function(A, p)
  if Size(A) = 1 then return []; fi;
  return List(AbelianInvariants(A), x -> Valuation(x, p));
end;

HomSum := function(Dom, Cod, p)
  local s, a, b;
  s := 0;
  for a in PExps(Dom, p) do
    for b in PExps(Cod, p) do
      s := s + Minimum(a, b);
    od;
  od;
  return s;
end;

HomOrder := function(Dom, Cod)
  local gens, n, g, o;
  if Size(Dom) = 1 then return 1; fi;
  gens := IndependentGeneratorsOfAbelianGroup(Dom);
  n := 1;
  for g in gens do
    o := Order(g);
    n := n * Number(Cod, z -> z^o = One(Cod));
  od;
  return n;
end;

Omega1 := function(cent, p)
  return Subgroup(cent, Filtered(AsList(cent), z -> z^p = One(cent)));
end;

SameAuto := function(a, b, G)
  local g;
  for g in GeneratorsOfGroup(G) do
    if Image(a, g) <> Image(b, g) then return false; fi;
  od;
  return true;
end;

ActsAsId := function(a, G, cent)
  local g, z;
  for g in GeneratorsOfGroup(G) do
    if not g^-1 * Image(a, g) in cent then return false; fi;
  od;
  for z in GeneratorsOfGroup(cent) do
    if Image(a, z) <> z then return false; fi;
  od;
  return true;
end;

AllAbelHoms := function(Dom, Cod)
  local gens, ords, cands, walk, homs;
  if Size(Dom) = 1 then
    return [GroupHomomorphismByImages(Dom, Cod, [], [])];
  fi;
  gens := IndependentGeneratorsOfAbelianGroup(Dom);
  ords := List(gens, Order);
  cands := List(ords, o -> Filtered(AsList(Cod), z -> z^o = One(Cod)));
  homs := [];
  walk := function(i, imgs)
    local c, trial, h;
    if i > Length(gens) then
      h := GroupHomomorphismByImages(Dom, Cod, gens, imgs);
      if h = fail then ScreenFail("hom images rejected"); fi;
      Add(homs, h);
      return;
    fi;
    for c in cands[i] do
      trial := ShallowCopy(imgs);
      Add(trial, c);
      walk(i + 1, trial);
    od;
  end;
  walk(1, []);
  return homs;
end;

AlphaFromHom := function(G, nat, f)
  return GroupHomomorphismByFunction(G, G,
    function(g) return g * Image(f, Image(nat, g)); end,
    function(g) return g * Image(f, Image(nat, g))^-1; end);
end;

HasMatch := function(a, alphas, G)
  local b;
  for b in alphas do
    if SameAuto(a, b, G) then return true; fi;
  od;
  return false;
end;

CheckKeyLemma := function(G, A, cent, Z2, nat, W, homOrd)
  local homs, alphas, f, a, i, j, g, inn, conj, x, nInner, kcount, prod;
  if homOrd > 32 then return; fi;
  homs := AllAbelHoms(W, cent);
  if Length(homs) <> homOrd then
    ScreenFail(Concatenation("Hom enumeration ", String(IdGroup(G))));
  fi;
  alphas := [];
  for f in homs do
    a := AlphaFromHom(G, nat, f);
    if not IsBijective(a) then
      ScreenFail(Concatenation("alpha not bijective ", String(IdGroup(G))));
    fi;
    if not ActsAsId(a, G, cent) then
      ScreenFail(Concatenation("alpha not in X ", String(IdGroup(G))));
    fi;
    Add(alphas, a);
  od;
  for i in [1 .. Length(alphas)] do
    for j in [i + 1 .. Length(alphas)] do
      if SameAuto(alphas[i], alphas[j], G) then
        ScreenFail(Concatenation("X duplicate ", String(IdGroup(G))));
      fi;
    od;
  od;
  for i in [1 .. Length(alphas)] do
    for j in [1 .. Length(alphas)] do
      prod := alphas[i] * alphas[j];
      if not SameAuto(prod, alphas[j] * alphas[i], G) then
        ScreenFail(Concatenation("X not abelian ", String(IdGroup(G))));
      fi;
      if not HasMatch(prod, alphas, G) then
        ScreenFail(Concatenation("X not closed ", String(IdGroup(G))));
      fi;
    od;
  od;
  for g in SmallGeneratingSet(G) do
    inn := InnerAutomorphism(G, g);
    for a in alphas do
      conj := inn^-1 * a * inn;
      if not SameAuto(conj, a, G) then
        ScreenFail(Concatenation("Inn does not centralise X ", String(IdGroup(G))));
      fi;
    od;
  od;
  for x in GeneratorsOfGroup(A) do
    for a in alphas do
      conj := x^-1 * a * x;
      if not HasMatch(conj, alphas, G) then
        ScreenFail(Concatenation("X not normal ", String(IdGroup(G))));
      fi;
    od;
  od;
  nInner := 0;
  for a in alphas do
    if IsInnerAutomorphism(a) then nInner := nInner + 1; fi;
  od;
  if nInner <> Size(Z2) / Size(cent) then
    ScreenFail(Concatenation("X cap Inn ", String(IdGroup(G)),
      " got ", String(nInner), " want ", String(Size(Z2) / Size(cent))));
  fi;
  if Size(A) <= 1024 then
    kcount := Number(A, a -> ActsAsId(a, G, cent));
    if kcount <> homOrd then
      ScreenFail(Concatenation("kernel order ", String(IdGroup(G)),
        " got ", String(kcount), " want ", String(homOrd)));
    fi;
  fi;
end;

B1Index := function(G, Z2, cent, om)
  local n, b;
  n := 0;
  for b in Z2 do
    if ForAll(GeneratorsOfGroup(G), g -> Comm(b, g) in om) then
      n := n + 1;
    fi;
  od;
  return n / Size(cent);
end;

InspectCycle := function(cycle)
  local members, best, id, H, cent, p, r, expOK, elem, m, sz, zsz;
  members := [];
  for id in cycle do
    H := SmallGroup(id[1], id[2]);
    Add(members, H);
  od;
  best := members[1];
  for H in members do
    if Size(H) > Size(best) then
      best := H;
    elif Size(H) = Size(best) and Size(Center(H)) > Size(Center(best)) then
      best := H;
    fi;
  od;
  if IsAbelian(best) then
    ScreenFail(Concatenation("cycle max member abelian ", String(IdGroup(best))));
  fi;
  if NilpotencyClassOfGroup(best) < 3 then
    ScreenFail(Concatenation("cycle max member class < 3 ", String(IdGroup(best))));
  fi;
  cent := Center(best);
  p := PrimePGroup(best);
  if Size(cent) < p ^ 2 then
    ScreenFail(Concatenation("cycle max centre < p^2 ", String(IdGroup(best))));
  fi;
  if Size(cent) = 1 then
    r := 0;
  else
    r := Length(AbelianInvariants(cent));
  fi;
  if Size(best) < p ^ (2 * r + 3) then
    ScreenFail(Concatenation("cycle order < p^{2r+3} ", String(IdGroup(best))));
  fi;
  elem := false;
  for H in members do
    if IsElementaryAbelian(Center(H)) then elem := true; fi;
  od;
  if not elem then
    for H in members do
      if Exponent(Center(H)) < PrimePGroup(H) ^ 2 then
        ScreenFail(Concatenation("centre exponent < p^2 ", String(IdGroup(H))));
      fi;
    od;
  fi;
end;

RunScreen := function()
  local ords, ord, idx, G, cent, Z2, Dp, nat, W, A, homOrd, p, hs, n, u,
        hyp, eqCase, zaut, d, r, phi, om, omIn, b1, need, cIdx, id, seeds,
        chain, cur, nxtG, nxt, pos, step, seen, lemmaN, hypN, idN, layerN,
        tightN, orbitN, doLemma, lim;
  ords := Concatenation([2 .. 48], [64, 81, 125, 243, 343, 625, 729, 1331]);
  seeds := [];
  lemmaN := 0;
  hypN := 0;
  idN := 0;
  layerN := 0;
  tightN := 0;
  orbitN := 0;
  for ord in ords do
    if not IdGroupsAvailable(ord) then continue; fi;
    Print("order ", ord, "\n");
    for idx in [1 .. NrSmallGroups(ord)] do
      G := SmallGroup(ord, idx);
      cent := Center(G);
      Z2 := Z2Of(G);
      if Size(Z2) mod Size(cent) <> 0 then
        ScreenFail(Concatenation("Z2 size ", String(IdGroup(G))));
      fi;
      Dp := DerivedSubgroup(G);
      nat := NaturalHomomorphismByNormalSubgroup(G, ClosureGroup(cent, Dp));
      W := Image(nat);
      homOrd := HomOrder(W, cent);
      if IsPGroup(G) and Size(G) > 1 then
        p := PrimePGroup(G);
        if p ^ HomSum(W, cent, p) <> homOrd then
          ScreenFail(Concatenation("Hom formula ", String(IdGroup(G))));
        fi;
      fi;
      A := AutomorphismGroup(G);
      doLemma := homOrd <= 32 and (ord <= 32 or (IsPGroup(G) and Size(A) <= Size(G)));
      if doLemma then
        CheckKeyLemma(G, A, cent, Z2, nat, W, homOrd);
        lemmaN := lemmaN + 1;
      fi;
      if IsPGroup(G) and IsCyclic(cent) and Size(cent) > 1 and not IsAbelian(G) then
        cIdx := Size(G) / Size(Centralizer(G, Z2));
        idN := idN + 1;
        if cIdx <> Size(Z2) / Size(cent) then
          ScreenFail(Concatenation("|Z2:Z| != |G:C_G(Z2)| ", String(IdGroup(G))));
        fi;
      fi;
      if IsPGroup(G) and ord <= 128 and Size(A) <= Size(G) and IdGroupsAvailable(Size(A)) then
        Add(seeds, IdGroup(G));
      fi;
      if Size(Z2) = Size(cent) then continue; fi;
      if Size(A) > Size(G) then continue; fi;
      eqCase := Size(A) = Size(G);
      if eqCase then
        zaut := Size(Center(A));
      else
        zaut := 0;
      fi;
      hyp := (not eqCase) or zaut <= Size(cent);
      if not hyp then continue; fi;
      if Size(AutSucc(G)) <> Size(A) then
        ScreenFail(Concatenation("AutSucc size ", String(IdGroup(G))));
      fi;
      hypN := hypN + 1;
      if homOrd >= Size(Z2) then
        ScreenFail(Concatenation("|Hom| not < |Z2| ", String(IdGroup(G)),
          " hom ", String(homOrd), " Z2 ", String(Size(Z2))));
      fi;
      if IsPGroup(G) then
        p := PrimePGroup(G);
        n := LogInt(Size(cent), p);
        u := LogInt(Size(Z2) / Size(cent), p);
        hs := HomSum(W, cent, p);
        lim := n + u - DELTA;
        Print("HYP ", IdGroup(G), " hs=", hs, " lim=", lim,
              " |Out|=", Size(A) * Size(cent) / Size(G), "\n");
        if hs > lim then
          ScreenFail(Concatenation("exponent bound ", String(IdGroup(G)),
            " hs ", String(hs), " lim ", String(lim)));
        fi;
        if hs = n + u - 1 then tightN := tightN + 1; fi;
        d := LogInt(Index(G, FrattiniSubgroup(G)), p);
        r := Length(AbelianInvariants(cent));
        phi := FrattiniSubgroup(G);
        om := Omega1(cent, p);
        omIn := ForAll(AsList(om), x -> x in phi);
        if IsCyclic(cent) or p <> 2 then
          if not omIn then
            ScreenFail(Concatenation("Omega_1(Z) not in Phi ", String(IdGroup(G))));
          fi;
        fi;
        if omIn and d * r > n then
          b1 := B1Index(G, Z2, cent, om);
          need := p ^ (d * r - n + 1);
          layerN := layerN + 1;
          if b1 < need then
            ScreenFail(Concatenation("B1 bound ", String(IdGroup(G)),
              " got ", String(b1), " need ", String(need)));
          fi;
          if IsCyclic(cent) and d > n and b1 < p ^ (d - n + 1) then
            ScreenFail(Concatenation("cyclic B1 bound ", String(IdGroup(G))));
          fi;
        fi;
      fi;
    od;
  od;
  # Harness control: the equality-case centre bound is essential.
  G := SmallGroup(16, 8);
  cent := Center(G);
  Z2 := Z2Of(G);
  A := AutomorphismGroup(G);
  nat := NaturalHomomorphismByNormalSubgroup(G, ClosureGroup(cent, DerivedSubgroup(G)));
  if Size(A) <> 16 or Size(Center(A)) <= Size(cent) or Size(Z2) = Size(cent) then
    ScreenFail("control 16.8 setup");
  fi;
  if 2 ^ HomSum(Image(nat), cent, 2) >= Size(Z2) then
    # expected: the unguarded bound already fails here
  else
    ScreenFail("control 16.8 did not violate unguarded Hom bound");
  fi;
  seen := [];
  for id in seeds do
    if id in seen then continue; fi;
    chain := [id];
    cur := id;
    for step in [1 .. 8] do
      if not IdGroupsAvailable(cur[1]) or cur[1] > 512 then break; fi;
      nxtG := AutSucc(SmallGroup(cur[1], cur[2]));
      if not IdGroupsAvailable(Size(nxtG)) then break; fi;
      nxt := IdGroup(nxtG);
      pos := Position(chain, nxt);
      if pos <> fail then
        if Length(chain) - pos + 1 >= 2 then
          orbitN := orbitN + 1;
          InspectCycle(chain{[pos .. Length(chain)]});
        fi;
        break;
      fi;
      Add(chain, nxt);
      cur := nxt;
    od;
    Append(seen, chain);
  od;
  Print("lemma ", lemmaN, " hyp ", hypN, " id ", idN, " layer ", layerN,
        " tight ", tightN, " cycles ", orbitN, "\n");
  if lemmaN < 15 then ScreenFail("too few lemma tests"); fi;
  if hypN < 1 then ScreenFail("no hypothesis group"); fi;
  if idN < 1 then ScreenFail("no cyclic-centre test"); fi;
  if tightN < 1 then ScreenFail("bound not witnessed"); fi;
end;

RunScreen();
ScreenPass();

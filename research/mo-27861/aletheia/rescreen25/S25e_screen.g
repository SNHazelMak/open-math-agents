Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# S25e. P nonabelian finite p-group, Z(P) elementary abelian.
# For every alpha in Z(Aut P): alpha acts as id on P/Phi(P) and on Z(P);
# delta(g)=g^{-1} alpha(g) lands in Z(P), is a homomorphism, kills Phi(P),
# and im(delta) has exponent dividing p.
# r = rank of Z(P) as an F_p-vector space. Frattini depth 1 is the claim.

FrattiniDepth := 1;

AlphasOf := function(ZA)
  local gens, prod, gen;
  # Elementwise properties define a subgroup of Aut, so a generating set is
  # complete. Enumerate fully when the centre is small.
  if Size(ZA) <= 8 then
    return Elements(ZA);
  fi;
  gens := GeneratorsOfGroup(ZA);
  prod := One(ZA);
  for gen in gens do
    prod := prod * gen;
  od;
  return Concatenation(gens, [One(ZA), prod]);
end;

# Returns fail, or a nonempty reason string.
# depth 1 requires im delta <= Phi; depth 2 requires im delta <= Phi(Phi).
CheckAlpha := function(G, alpha, Z, Phi, p, nat, target, depth)
  local one, gens, g, h, d, dh, hom, pc, s, ds;
  one := One(G);
  gens := SmallGeneratingSet(G);
  s := gens[1];
  ds := s^-1 * Image(alpha, s);
  for g in G do
    d := g^-1 * Image(alpha, g);
    if not d in Z then return "displacement not central"; fi;
    if Image(nat, Image(alpha, g)) <> Image(nat, g) then
      return "nontrivial on P/Phi";
    fi;
    if not d in Phi then return "displacement outside Phi"; fi;
    if depth > 1 and not d in target then
      return "displacement outside Phi(Phi)";
    fi;
    if d ^ p <> one then return "displacement image exponent"; fi;
    if (g * s)^-1 * Image(alpha, g * s) <> d * ds then
      return "displacement not a homomorphism";
    fi;
  od;
  for g in Z do
    if Image(alpha, g) <> g then return "nontrivial on Z"; fi;
  od;
  for g in Phi do
    if Image(alpha, g) <> g then return "does not kill Phi"; fi;
  od;
  for g in gens do
    d := g^-1 * Image(alpha, g);
    for h in gens do
      dh := h^-1 * Image(alpha, h);
      if (g * h)^-1 * Image(alpha, g * h) <> d * dh then
        return "displacement not a homomorphism";
      fi;
    od;
  od;
  # On small groups, compare delta with the homomorphism it induces.
  # On larger groups the same identity is checked on a generating set above,
  # and central-valued displacements are homomorphisms.
  if Size(G) <= 81 then
    hom := GroupHomomorphismByImages(G, Z, gens,
              List(gens, x -> x^-1 * Image(alpha, x)));
    if hom = fail then return "displacement not a homomorphism"; fi;
    pc := Pcgs(G);
    for g in pc do
      if Image(hom, g) <> g^-1 * Image(alpha, g) then
        return "displacement not a homomorphism";
      fi;
    od;
  fi;
  if Size(G) <= 64 then
    gens := GeneratorsOfGroup(G);
    for g in G do
      d := g^-1 * Image(alpha, g);
      for h in gens do
        if (g * h)^-1 * Image(alpha, g * h) <> d * (h^-1 * Image(alpha, h)) then
          return "displacement not a homomorphism";
        fi;
      od;
    od;
  fi;
  return fail;
end;

ScreenRange := function(depth)
  local orders, n, gs, G, p, Z, Phi, r, AG, A, ZA, alphas, alpha, reason,
        nscreen, nr1, nr2, o1, o2, id, nat, target;
  orders := [16, 32, 64, 128, 81, 243, 729, 625];
  nscreen := 0;
  nr1 := 0;
  nr2 := 0;
  for n in orders do
    gs := AllSmallGroups(Size, n, IsAbelian, false,
              G -> IsElementaryAbelian(Center(G)));
    o1 := 0;
    o2 := 0;
    for G in gs do
      if IsAbelian(G) or not IsPGroup(G) then
        ScreenFail("filter leaked");
      fi;
      p := PrimePGroup(G);
      Z := Center(G);
      if not IsElementaryAbelian(Z) or Exponent(Z) <> p then
        ScreenFail("centre not elementary abelian");
      fi;
      r := LogInt(Size(Z), p);
      if p ^ r <> Size(Z) or r < 1 then ScreenFail("bad rank"); fi;
      if r = 1 then
        o1 := o1 + 1;
      else
        o2 := o2 + 1;
      fi;
      Phi := FrattiniSubgroup(G);
      nat := NaturalHomomorphismByNormalSubgroup(G, Phi);
      if depth = 1 then
        target := Phi;
      else
        target := FrattiniSubgroup(Phi);
      fi;
      AG := AutomorphismGroup(G);
      A := AutSucc(G);
      if not IsGroup(A) or Size(A) <> Size(AG) then
        ScreenFail("AutSucc size");
      fi;
      if IsIdenticalObj(A, G) then ScreenFail("AutSucc returned input"); fi;
      ZA := Center(AG);
      if (IsPcGroup(A) or Size(A) <= 2000000) and Size(Center(A)) <> Size(ZA) then
        ScreenFail("Z(Aut) size mismatch");
      fi;
      if Exponent(ZA) > p then
        ScreenFail("Z(Aut) exponent");
      fi;
      id := IdGroup(G);
      alphas := AlphasOf(ZA);
      for alpha in alphas do
        reason := CheckAlpha(G, alpha, Z, Phi, p, nat, target, depth);
        if reason <> fail then
          Print("witness ", id, " |ZA|=", Size(ZA), " r=", r, " ", reason, "\n");
          ScreenFail(reason);
        fi;
      od;
      nscreen := nscreen + 1;
    od;
    nr1 := nr1 + o1;
    nr2 := nr2 + o2;
    Print("order ", n, " groups ", Length(gs), " r=1 ", o1, " r>=2 ", o2, "\n");
  od;
  Print("screened ", nscreen, " r=1 ", nr1, " r>=2 ", nr2, "\n");
  if nscreen = 0 or nr1 = 0 or nr2 = 0 then
    ScreenFail("missing r=1 or r>=2 regime");
  fi;
  return rec(screened := nscreen, r1 := nr1, r2 := nr2);
end;

ScreenRange(FrattiniDepth);
ScreenPass();

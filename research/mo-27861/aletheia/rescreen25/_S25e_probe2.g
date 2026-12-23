# Timing and tightness probe. Independent.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;

StatsOrder := function(n, limit)
  local gs, G, t0, k, p, Z, Phi, AG, ZA, alpha, g, d, r, maxZA, maxIm, maxExpA, nt, n1, n2, nontrivial, deep, gens, s, ok, tAut, id, Phi2, imrank, maxImRank, hitFull;
  Print("ORDER ", n, "\n");
  t0 := Runtime();
  gs := AllSmallGroups(Size, n, IsAbelian, false, G -> IsElementaryAbelian(Center(G)));
  Print("  elab-nonab ", Length(gs), " enum ", Runtime()-t0, "\n");
  if limit > 0 and Length(gs) > limit then gs := gs{[1..limit]}; fi;
  maxZA := 1; maxIm := 1; maxExpA := 1; nt := 0; n1 := 0; n2 := 0; nontrivial := 0; deep := 0; maxImRank := 0; hitFull := 0;
  tAut := 0;
  for G in gs do
    p := PrimePGroup(G);
    Z := Center(G);
    r := LogInt(Size(Z), p);
    if r = 1 then n1 := n1 + 1; else n2 := n2 + 1; fi;
    Phi := FrattiniSubgroup(G);
    Phi2 := FrattiniSubgroup(Phi);
    t0 := Runtime();
    AG := AutomorphismGroup(G);
    tAut := tAut + Runtime() - t0;
    if Size(AutSucc(G)) <> Size(AG) then
      Print("  AUTSUCC MISMATCH ", IdGroup(G), "\n");
    fi;
    ZA := Center(AG);
    if Size(ZA) > maxZA then maxZA := Size(ZA); fi;
    if Exponent(ZA) > maxExpA then maxExpA := Exponent(ZA); fi;
    gens := GeneratorsOfGroup(G);
    for alpha in GeneratorsOfGroup(ZA) do
      im := Subgroup(G, List(gens, g -> g^-1 * Image(alpha, g)));
      # close under the homo claim by taking all g if small, else generators image may under-estimate
      if Size(G) <= 256 then
        im := Subgroup(G, List(Elements(G), g -> g^-1 * Image(alpha, g)));
      fi;
      if Size(im) > maxIm then maxIm := Size(im); fi;
      imrank := 0;
      if Size(im) > 1 then
        imrank := LogInt(Size(im), p);
        nontrivial := nontrivial + 1;
      fi;
      if imrank > maxImRank then maxImRank := imrank; fi;
      if Size(im) = Size(Z) and Size(im) > 1 then hitFull := hitFull + 1; fi;
      if not IsSubset(Phi2, im) and Size(im) > 1 then deep := deep + 1; fi;
      # verify full element properties for generators only as a spot; full later
      for g in G do
        d := g^-1 * Image(alpha, g);
        if not (d in Z and d in Phi and d^p = One(G)) then
          Print("  PROP FAIL ", IdGroup(G), "\n");
          break;
        fi;
      od;
      for g in Z do
        if Image(alpha, g) <> g then Print("  Z FAIL ", IdGroup(G), "\n"); break; fi;
      od;
    od;
  od;
  Print("  n=", Length(gs), " r1=", n1, " r>=2=", n2, " max|ZA|=", maxZA, " maxExpZA=", maxExpA, " max|im|=", maxIm, " maxImRank=", maxImRank, " gen-nontriv=", nontrivial, " im-not-in-Phi2=", deep, " hitFullZ=", hitFull, " aut-ms=", tAut, "\n");
end;

StatsOrder(16, 0);
StatsOrder(32, 0);
StatsOrder(64, 0);
StatsOrder(81, 0);
StatsOrder(243, 0);
StatsOrder(625, 0);
Print("SAMPLE 128\n");
StatsOrder(128, 30);
Print("SAMPLE 729\n");
StatsOrder(729, 15);
QUIT_GAP(0);

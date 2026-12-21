Candidate := function()
  local g2F, g2a, g2b, g2s, g2s2, g2c, g2u, g2v, g2w, g2bases,
        g2classes, g2best, g2score, g2i, g2j, g2rels, g2P, g2Ms,
        g2phi, g2x, g2m, g2invphi, g2scorex, g2ai;
  g2F := FreeGroup("a", "b");
  g2a := g2F.1; g2b := g2F.2;
  g2s := g2x -> MappedWord(g2x, [g2a, g2b],
    [g2b, (g2a*g2b)^-1]);
  g2s2 := g2x -> g2s(g2s(g2x));
  g2c := Comm(g2a,g2b);
  g2u := Comm(g2a,g2c);
  g2v := Comm(g2b,g2c);
  g2w := Comm(g2a,g2u);

  g2bases := [
    [g2a^8,g2c^2], [g2a^8,g2c^4], [g2a^8,g2u],
    [g2a^8,g2v], [g2a^8,g2u^2], [g2a^8,g2v^2],
    [g2a^8,g2u*g2v], [g2a^8,g2u*g2v^-1],
    [g2a^8,g2u^2*g2v^2], [g2a^8,g2w],
    [g2a^8,g2w^2], [g2a^8,g2u*g2w],
    [g2a^8,g2v*g2w], [g2a^8,g2u^2*g2w],
    [g2a^8,g2v^2*g2w], [g2a^8,g2u*g2v*g2w],
    [g2a^4,g2c^2], [g2a^4,g2c^4], [g2a^4,g2u],
    [g2a^4,g2v], [g2a^4,g2u^2], [g2a^4,g2v^2],
    [g2a^4,g2u*g2v], [g2a^4,g2u*g2v^-1],
    [g2a^4,g2w], [g2a^4,g2w^2],
    [g2a^8,g2c^2,g2u^2], [g2a^8,g2c^2,g2v^2],
    [g2a^8,g2c^2,g2u*g2v], [g2a^8,g2c^2,g2w],
    [g2a^8,g2c^4,g2u], [g2a^8,g2c^4,g2v],
    [g2a^8,g2c^4,g2u^2], [g2a^8,g2c^4,g2v^2],
    [g2a^8,g2u^2,g2v^2], [g2a^8,g2u^2,g2w^2],
    [g2a^8,g2v^2,g2w^2], [g2a^8,g2u*g2v,g2w],
    [g2a^8,g2u*g2v^-1,g2w], [g2a^8,g2u*g2w,g2v*g2w]
  ];
  g2classes := [4,5,6];
  g2best := fail; g2score := -1;
  for g2i in [1..Length(g2bases)] do
    g2rels := Concatenation(g2bases[g2i], List(g2bases[g2i], g2s),
      List(g2bases[g2i], g2s2));
    for g2j in [1..Length(g2classes)] do
      g2P := Image(EpimorphismPGroup(g2F / g2rels, 2, g2classes[g2j]));
      if IsPGroup(g2P) and not IsAbelian(g2P) and Size(g2P) >= 512 and
         Size(g2P) <= 8192 and Length(AbelianInvariants(g2P)) <= 4 and
         ForAny(AbelianInvariants(g2P), g2ai -> g2ai mod 4 = 0) then
        g2Ms := EvKernelsToC4(g2P);
        g2phi := FrattiniSubgroup(g2P);
        g2invphi := EvInv(g2phi);
        g2m := 0;
        if Length(g2Ms) > 0 then
          g2m := Maximum(List(g2Ms, g2x -> EvMatch(EvInv(g2x), g2invphi)));
        fi;
        g2scorex := g2m + (LogInt(Size(g2P),2) / 100000);
        if g2scorex > g2score then
          g2score := g2scorex; g2best := g2P;
        fi;
      fi;
    od;
  od;
  if g2best = fail then
    g2rels := Concatenation(g2bases[1], List(g2bases[1], g2s),
      List(g2bases[1], g2s2));
    return Image(EpimorphismPGroup(g2F / g2rels, 2, 4));
  fi;
  return g2best;
end;

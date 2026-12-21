Candidate := function()
  local g3F, g3a, g3b, g3s, g3s2, g3c, g3u, g3v, g3w,
        g3bases, g3classes, g3best, g3score, g3i, g3j, g3rels,
        g3P, g3Ms, g3phi, g3invphi, g3m, g3q, g3ai, g3bestscore,
        g3scorex, g3t, g3r;
  g3F := FreeGroup("a", "b");
  g3a := g3F.1; g3b := g3F.2;
  g3s := g3x -> MappedWord(g3x, [g3a, g3b],
    [g3b, (g3a*g3b)^-1]);
  g3s2 := g3x -> g3s(g3s(g3x));
  g3c := Comm(g3a,g3b);
  g3u := Comm(g3a,g3c);
  g3v := Comm(g3b,g3c);
  g3w := Comm(g3a,g3u);
  g3t := (g3a^4*g3b^4)^2;
  g3r := (g3a^2*g3b^2)^4;
  g3bases := [
    [g3a^16,g3c^2], [g3a^16,g3c^4], [g3a^16,g3u],
    [g3a^16,g3v], [g3a^16,g3u^2], [g3a^16,g3v^2],
    [g3a^16,g3u*g3v], [g3a^16,g3u*g3v^-1],
    [g3a^16,g3w], [g3a^16,g3w^2],
    [g3a^8,g3c^2], [g3a^8,g3c^4], [g3a^8,g3u],
    [g3a^8,g3v], [g3a^8,g3u^2], [g3a^8,g3v^2],
    [g3a^8,g3u*g3v], [g3a^8,g3u*g3v^-1],
    [g3a^8,g3w], [g3a^8,g3w^2],
    [g3a^4,g3c^2], [g3a^4,g3c^4], [g3a^4,g3u],
    [g3a^4,g3v], [g3a^4,g3u^2], [g3a^4,g3v^2],
    [g3a^4,g3u*g3v], [g3a^4,g3u*g3v^-1],
    [g3a^16,g3c^2,g3u^2], [g3a^16,g3c^2,g3v^2],
    [g3a^16,g3c^2,g3u*g3v], [g3a^16,g3c^2,g3w],
    [g3a^16,g3c^4,g3u], [g3a^16,g3c^4,g3v],
    [g3a^16,g3c^4,g3u^2], [g3a^16,g3c^4,g3v^2],
    [g3a^16,g3u^2,g3v^2], [g3a^16,g3u^2,g3w^2],
    [g3a^16,g3v^2,g3w^2], [g3a^16,g3u*g3v,g3w],
    [g3a^8,g3c^2,g3u^2], [g3a^8,g3c^2,g3v^2],
    [g3a^8,g3c^2,g3u*g3v], [g3a^8,g3c^2,g3w],
    [g3a^8,g3c^4,g3u], [g3a^8,g3c^4,g3v],
    [g3a^8,g3c^4,g3u^2], [g3a^8,g3c^4,g3v^2],
    [g3a^8,g3u^2,g3v^2], [g3a^8,g3u^2,g3w^2],
    [g3a^8,g3v^2,g3w^2], [g3a^8,g3u*g3v,g3w]
    ,[g3a^32,g3c^2], [g3a^32,g3u], [g3a^32,g3v],
    [g3a^32,g3u^2], [g3a^32,g3v^2], [g3a^16,g3c^8],
    [g3a^16,g3u^4], [g3a^16,g3v^4], [g3a^16,g3u*g3v^-1,g3w^2],
    [g3a^16,g3c^2,g3t], [g3a^16,g3c^4,g3t],
    [g3a^16,g3c^2,g3r], [g3a^16,g3u,g3t],
    [g3a^16,g3v,g3t], [g3a^8,g3c^2,g3t],
    [g3a^8,g3c^4,g3t], [g3a^8,g3u,g3t],
    [g3a^8,g3v,g3t], [g3a^4,g3c^2,g3t],
    [g3a^4,g3c^4,g3t], [g3a^4,g3u,g3t]
  ];
  g3classes := [4,5,6,7];
  g3best := fail; g3bestscore := -1;
  for g3i in [1..Length(g3bases)] do
    g3rels := Concatenation(g3bases[g3i], List(g3bases[g3i], g3s),
      List(g3bases[g3i], g3s2));
    for g3j in [1..Length(g3classes)] do
      g3P := Image(EpimorphismPGroup(g3F / g3rels, 2, g3classes[g3j]));
      if IsPGroup(g3P) and not IsAbelian(g3P) and Size(g3P) >= 512 and
         Size(g3P) <= 8192 and Length(AbelianInvariants(g3P)) <= 4 and
         ForAny(AbelianInvariants(g3P), g3ai -> g3ai mod 4 = 0) then
        g3phi := FrattiniSubgroup(g3P);
        g3invphi := EvInv(g3phi);
        g3Ms := EvKernelsToC4(g3P);
        g3m := 0;
        if Length(g3Ms) > 0 then
          g3m := Maximum(List(g3Ms, g3q -> EvMatch(EvInv(g3q), g3invphi)));
        fi;
        g3scorex := g3m + LogInt(Size(g3P),2) / 100000;
        if g3scorex > g3bestscore then
          g3bestscore := g3scorex;
          g3best := g3P;
        fi;
      fi;
    od;
  od;
  if g3best = fail then
    g3rels := Concatenation(g3bases[1], List(g3bases[1], g3s),
      List(g3bases[1], g3s2));
    return Image(EpimorphismPGroup(g3F / g3rels, 2, 4));
  fi;
  return g3best;
end;

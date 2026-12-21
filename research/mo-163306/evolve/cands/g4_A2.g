Candidate := function()
  local g4F, g4a, g4b, g4s, g4s2, g4c, g4u, g4v, g4w, g4x,
        g4bases, g4classes, g4best, g4bestscore, g4i, g4j, g4rels,
        g4P, g4Ms, g4phi, g4invphi, g4m, g4q, g4ai, g4scorex,
        g4R, g4I, g4T, g4gens, g4mat, g4N, g4k;
  g4F := FreeGroup("a","b");
  g4a := g4F.1; g4b := g4F.2;
  g4s := g4q -> MappedWord(g4q,[g4a,g4b],[g4b,(g4a*g4b)^-1]);
  g4s2 := g4q -> g4s(g4s(g4q));
  g4c := Comm(g4a,g4b);
  g4u := Comm(g4a,g4c);
  g4v := Comm(g4b,g4c);
  g4w := Comm(g4a,g4u);
  g4x := Comm(g4b,g4v);
  g4R := Integers mod 32;
  g4I := IdentityMat(3,g4R); g4gens := [];
  for g4i in [1..2] do
    for g4j in [g4i+1..3] do
      g4T := List(g4I,ShallowCopy); g4T[g4i][g4j] := One(g4R);
      Add(g4gens,g4T);
    od;
  od;
  g4mat := Group(g4gens);
  g4T := List(g4I,ShallowCopy); g4T[1][3] := 16*One(g4R);
  g4N := List(g4I,ShallowCopy); g4N[2][3] := 16*One(g4R);
  g4best := Image(IsomorphismPcGroup(g4mat/Subgroup(g4mat,[g4T,g4N])));
  g4phi := FrattiniSubgroup(g4best);
  g4m := Maximum(List(EvKernelsToC4(g4best),g4q ->
    EvMatch(EvInv(g4q),EvInv(g4phi))));
  g4bestscore := g4m + LogInt(Size(g4best),2)/100000;
  g4bases := [
    [g4a^16,g4c^2], [g4a^16,g4c^4], [g4a^16,g4u],
    [g4a^16,g4v], [g4a^16,g4u^2], [g4a^16,g4v^2],
    [g4a^16,g4u*g4v], [g4a^16,g4u*g4v^-1],
    [g4a^16,g4w], [g4a^16,g4w^2], [g4a^16,g4x],
    [g4a^16,g4x^2], [g4a^16,g4u*g4v,g4w],
    [g4a^16,g4u^2,g4v^2], [g4a^16,g4u^2*g4v^2],
    [g4a^16,g4u*g4v^-1,g4w],
    [g4a^16,g4c^2,g4u^2], [g4a^16,g4c^2,g4v^2],
    [g4a^16,g4c^2,g4u*g4v], [g4a^16,g4c^2,g4w],
    [g4a^16,g4c^4,g4u], [g4a^16,g4c^4,g4v],
    [g4a^16,g4c^4,g4u^2], [g4a^16,g4c^4,g4v^2],
    [g4a^8,g4c^2], [g4a^8,g4c^4], [g4a^8,g4u],
    [g4a^8,g4v], [g4a^8,g4u^2], [g4a^8,g4v^2],
    [g4a^8,g4u*g4v], [g4a^8,g4u*g4v^-1],
    [g4a^8,g4w], [g4a^8,g4w^2], [g4a^8,g4x],
    [g4a^8,g4x^2], [g4a^8,g4u*g4v,g4w],
    [g4a^8,g4u^2,g4v^2], [g4a^8,g4u^2*g4v^2],
    [g4a^8,g4c^2,g4u^2], [g4a^8,g4c^2,g4v^2],
    [g4a^8,g4c^2,g4u*g4v], [g4a^8,g4c^2,g4w],
    [g4a^8,g4c^4,g4u], [g4a^8,g4c^4,g4v],
    [g4a^8,g4c^4,g4u^2], [g4a^8,g4c^4,g4v^2],
    [g4a^4,g4c^2], [g4a^4,g4c^4], [g4a^4,g4u],
    [g4a^4,g4v], [g4a^4,g4u^2], [g4a^4,g4v^2],
    [g4a^4,g4u*g4v], [g4a^4,g4w],
    [g4a^16,g4c^2,(g4a^4*g4b^4)^2],
    [g4a^16,g4c^4,(g4a^4*g4b^4)^2],
    [g4a^8,g4c^2,(g4a^4*g4b^4)^2],
    [g4a^8,g4c^4,(g4a^4*g4b^4)^2],
    [g4a^8,g4c^2,(g4a^2*g4b^2)^4],
    [g4a^16,g4c^2,g4u*g4v^-1]
  ];
  g4classes := [4,5,6];
  for g4i in [1..Length(g4bases)] do
    g4rels := Concatenation(g4bases[g4i],List(g4bases[g4i],g4s),
      List(g4bases[g4i],g4s2));
    for g4j in [1..Length(g4classes)] do
      g4P := Image(EpimorphismPGroup(g4F/g4rels,2,g4classes[g4j]));
      if IsPGroup(g4P) and not IsAbelian(g4P) and Size(g4P)>=512 and
         Size(g4P)<=8192 and Length(AbelianInvariants(g4P))<=4 and
         ForAny(AbelianInvariants(g4P),g4ai -> g4ai mod 4=0) then
        g4phi := FrattiniSubgroup(g4P);
        g4invphi := EvInv(g4phi);
        g4Ms := EvKernelsToC4(g4P); g4m := 0;
        if Length(g4Ms)>0 then
          g4m := Maximum(List(g4Ms,g4q -> EvMatch(EvInv(g4q),g4invphi)));
        fi;
        g4scorex := g4m + LogInt(Size(g4P),2)/100000;
        if g4scorex>g4bestscore then
          g4bestscore := g4scorex; g4best := g4P;
        fi;
      fi;
    od;
  od;
  return g4best;
end;

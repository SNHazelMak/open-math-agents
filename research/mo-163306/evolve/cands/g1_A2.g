Candidate := function()
  local F, a, b, s, s2, bases, classes, best, bestscore, i, j, k,
        rels, G, Ms, Ns, tt, tr, invn, m, sc, w, words;
  F := FreeGroup("a", "b"); a := F.1; b := F.2;
  s := w -> MappedWord(w, [a, b], [b, (a*b)^-1]);
  s2 := w -> s(s(w));

  words := [
    [a^4, Comm(a,b)^2],
    [a^4, b^4, Comm(a,b)^2],
    [a^4, b^4, Comm(a,b)^4],
    [a^8, Comm(a,b)^2],
    [a^4, Comm(a,b)^4, Comm(a,Comm(a,b))],
    [a^4, Comm(a,b)^4, Comm(b,Comm(a,b))],
    [a^4, Comm(a,b)^2, Comm(a,Comm(a,b))^2],
    [a^4, Comm(a,b)^2, Comm(b,Comm(a,b))^2],
    [a^4, Comm(a,b)^4, Comm(a,Comm(a,b))^2],
    [a^4, Comm(a,b)^4, Comm(b,Comm(a,b))^2],
    [a^4, Comm(a,b)^2, Comm(a,Comm(a,b))*Comm(b,Comm(a,b))],
    [a^4, Comm(a,b)^4, Comm(a,b)^2],
    [a^8, Comm(a,b)^2, Comm(a,Comm(a,b))^2],
    [a^8, Comm(a,b)^4, Comm(a,Comm(a,b))^2],
    [a^8, Comm(a,b)^2, Comm(b,Comm(a,b))^2],
    [a^8, Comm(a,b)^2, Comm(a,Comm(a,b))],
    [a^8, Comm(a,b)^2, Comm(b,Comm(a,b))],
    [a^8, Comm(a,b)^4, Comm(a,Comm(a,b))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,Comm(a,b)))],
    [a^8, Comm(a,b)^2,
      Comm(b,Comm(a,Comm(a,b)))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))*Comm(b,Comm(a,b))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))^2*Comm(b,Comm(a,b))^2],
    [a^8, Comm(a,b)^2, Comm(Comm(a,b),Comm(a,Comm(a,b)))],
    [a^8, Comm(a,b)^2, Comm(a,Comm(a,b))^4],
    [a^8, Comm(a,b)^4, Comm(b,Comm(a,b))],
    [a^8, Comm(a,b)^4, Comm(b,Comm(a,b))^2],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))*Comm(b,Comm(a,b))^-1],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))*Comm(b,Comm(a,b))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))*Comm(b,Comm(a,b))^2],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))^2*Comm(b,Comm(a,b))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,Comm(a,b)))^2],
    [a^8, Comm(a,b)^2,
      Comm(b,Comm(b,Comm(a,b)))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,Comm(a,b)))*Comm(b,Comm(b,Comm(a,b)))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))^2*Comm(b,Comm(a,b))],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))*Comm(b,Comm(a,b))^2],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,b))^4*Comm(b,Comm(a,b))^4],
    [a^8, Comm(a,b)^2,
      Comm(a,Comm(a,Comm(a,b)))],
    [a^8, Comm(a,b)^2,
      Comm(b,Comm(b,Comm(a,b)))^2]
  ];
  classes := [4,5,6];
  best := fail; bestscore := -1;

  for i in [1..Length(words)] do
    rels := Concatenation(words[i], List(words[i], s), List(words[i], s2));
    for j in [1..Length(classes)] do
      G := Image(EpimorphismPGroup(F / rels, 2, classes[j]));
      if IsPGroup(G) and not IsAbelian(G) and
         Length(AbelianInvariants(G)) >= 2 and
         ForAny(AbelianInvariants(G), w -> w mod 4 = 0) and
         Size(G) <= 8192 then
        Ms := EvKernelsToC4(G);
        tt := EvTriples(G);
        sc := 0;
        for tr in tt[2] do
          invn := EvInv(tr[1]);
          m := Maximum(List(Ms, w -> EvMatch(EvInv(w), invn)));
          if m > sc then sc := m; fi;
        od;
        if sc > bestscore then
          bestscore := sc; best := G;
        fi;
      fi;
    od;
  od;
  if best = fail then
    return Image(EpimorphismPGroup(F / Concatenation(words[1],
      List(words[1], s), List(words[1], s2)), 2, 4));
  fi;
  return best;
end;

# A5: §5 final step on known C>M equality edges.
# Check: unique order-p subgroup => W cyclic; the map x |-> x^{1+p^{k-1}}
# fixing M is an automorphism; its image and a p-power of c_x give
# distinct order-p subgroups of the image in Aut(W) x Aut(M).
SetPrintFormattingStatus("*stdout*", false);;

LogP := function(n, p)
  if n <= 1 then return 0; fi;
  return LogInt(n, p);
end;

CheckPhi := function(n, i)
  local p, P, a, S, M, C, hom, W, k, x, pk, phi, gens, imgs, auto, ok, T, op, g, h;
  p := SmallestRootInt(n);
  P := SmallGroup(n, i);
  S := Omega(Centre(P), p, 1);
  # normal elementary subgroups; pick those with C>M of maximum size among elem ab
  a := 0;
  for M in NormalSubgroups(P) do
    if IsElementaryAbelian(M) then a := Maximum(a, LogP(Size(M), p)); fi;
  od;
  Print("GROUP ", [n, i], " p=", p, " aElem=", a, " r=", LogP(Size(S), p), "\n");
  for M in NormalSubgroups(P) do
    if not IsElementaryAbelian(M) or LogP(Size(M), p) <> a then continue; fi;
    C := Centralizer(P, M);
    if Size(C) <= Size(M) then continue; fi;
    hom := NaturalHomomorphismByNormalSubgroup(P, M);
    W := Image(hom);
    op := Number(AsList(W), w -> Order(w) = p);
    Print("  |M|=", Size(M), " |W|=", Size(W), " structW=", StructureDescription(W),
          " cyclic=", IsCyclic(W), " #ord-p=", op, " |C/M|=", Index(C, M), "\n");
    if not IsCyclic(W) then
      Print("  NONCYCLIC W with C>M\n");
      continue;
    fi;
    k := LogP(Size(W), p);
    x := PreImagesRepresentative(hom, MinimalGeneratingSet(W)[1]);
    # try to realise phi: m x^i -> m * x^{i(1+p^{k-1})} on the pc group by
    # specifying images of a generating set.
    pk := p ^ (k - 1);
    gens := GeneratorsOfGroup(P);
    # Define phi on all elements via the cyclic decomposition if P = M <x>.
    if Size(M) * Order(Image(hom, x)) <> Size(P) then
      Print("  P not M<x>\n");
      continue;
    fi;
    phi := function(g)
      local cos, e, m;
      cos := Image(hom, g);
      # cos = w^e
      e := 0;
      while e < Order(Image(hom, x)) and Image(hom, x) ^ e <> cos do
        e := e + 1;
      od;
      if Image(hom, x) ^ e <> cos then
        Error("exponent");
      fi;
      m := g * x ^ -e;
      if not m in M then
        Error("decomposition");
      fi;
      return m * x ^ (e * (1 + pk));
    end;
    ok := true;
    for g in GeneratorsOfGroup(P) do
      for h in GeneratorsOfGroup(P) do
        if phi(g * h) <> phi(g) * phi(h) then ok := false; fi;
      od;
    od;
    # stronger: check on a generating set of pairs from AsList if small
    if Size(P) <= 256 then
      for g in AsList(P) do
        for h in AsList(P) do
          if phi(g * h) <> phi(g) * phi(h) then ok := false; break; fi;
        od;
        if not ok then break; fi;
      od;
    fi;
    Print("  k=", k, " phi-hom=", ok, " phi(x)=", phi(x) = x ^ (1 + pk),
          " fixesM=", ForAll(GeneratorsOfGroup(M), m -> phi(m) = m),
          " order-x-image=", Order(Image(hom, phi(x))) = Order(Image(hom, x)), "\n");
    if not ok then
      Print("  AUTOMORPHISM-CLAIM-FAIL ", [n, i], "\n");
    fi;
  od;
end;

Print("BEGIN S5\n");
CheckPhi(81, 6);
CheckPhi(81, 7);
CheckPhi(243, 16);
CheckPhi(243, 24);
CheckPhi(27, 3);
Print("END S5\n");
QUIT;

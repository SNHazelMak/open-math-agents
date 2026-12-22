# N1f check 1: census of centreless K with |K| <= 143 whose nilpotent residual quotient Q = K/gamma_inf(K)
# has a nonabelian Sylow subgroup; for these, d(Q_p), |Out K|, |Aut Q|, |Inn Q| and |image of Aut K in Aut Q|.
SizeScreen([200, 100]);;
Print("GAP ", GAPInfo.Version, "\n");
RunCheck1 := function(maxn)
  local n, i, K, D, Q, hom, p, S, cnt, list, A, AQ, imgs, img, a, x, rec1, bound;
  cnt := 0; list := [];
  for n in [2 .. maxn] do
    if IsPrimePowerInt(n) then continue; fi;
    for i in [1 .. NrSmallGroups(n)] do
      K := SmallGroup(n, i);
      if Size(Centre(K)) > 1 then continue; fi;
      cnt := cnt + 1;
      D := LowerCentralSeries(K); D := D[Length(D)];
      hom := NaturalHomomorphismByNormalSubgroup(K, D);
      Q := Image(hom);
      for p in PrimeDivisors(Size(Q)) do
        S := SylowSubgroup(Q, p);
        if not IsAbelian(S) then
          A := AutomorphismGroup(K);
          AQ := AutomorphismGroup(Q);
          imgs := [];
          for a in GeneratorsOfGroup(A) do
            Add(imgs, GroupHomomorphismByImages(Q, Q, List(GeneratorsOfGroup(K), x -> Image(hom, x)),
                       List(GeneratorsOfGroup(K), x -> Image(hom, Image(a, x)))));
          od;
          img := Subgroup(AQ, imgs);
          rec1 := rec(id := [n, i], p := p, Qp := IdGroup(S), Q := IdGroup(Q),
                      dQp := Length(AbelianInvariants(S / FrattiniSubgroup(S))),
                      OutK := Size(A) / n, AutQ := Size(AQ), InnQ := Size(Q) / Size(Centre(Q)),
                      imageAutK := Size(img));
          rec1.bound := n * p^(rec1.dQp^2 + 1);
          Add(list, rec1);
        fi;
      od;
    od;
  od;
  Print("centreless K (non-prime-power order) with |K| <= ", maxn, ": ", cnt, "\n");
  Print("those with a nonabelian Sylow subgroup in Q:\n");
  for rec1 in list do Print("  ", rec1, "\n"); od;
  Print("min |K| p^(d^2+1) over this list: ", Minimum(List(list, r -> r.bound)), "\n");
end;
RunCheck1(143);
Print("DONE\n");
QUIT;

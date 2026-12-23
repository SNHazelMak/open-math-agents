# independent lift count for (1): |R| = #{tuples y_i in N t_i : t_i -> y_i extends to an automorphism}
LiftR := function(P, K)
  local gens, Kl, cnt, t, ys, f;
  gens := MinimalGeneratingSet(P); Kl := AsList(K); cnt := 0;
  for t in Cartesian(List(gens, g -> List(Kl, k -> k*g))) do
    f := GroupHomomorphismByImages(P, P, gens, t);
    if f <> fail and Size(Subgroup(P, t)) = Size(P) then cnt := cnt + 1; fi;
  od;
  return cnt;
end;
CensusRun := function(ord, qords, idx)
  local i, P, K, Q, c, r, tab, n3, n4;
  tab := []; n3 := 0; n4 := 0;
  for i in idx do
    P := SmallGroup(ord, i);
    for K in NormalSubgroups(P) do
      if Index(P, K) in qords then
        Q := P/K; c := NilpotencyClassOfGroup(Q);
        if c >= 3 then
          if c = 3 then n3 := n3 + 1; else n4 := n4 + 1; fi;
          r := LiftR(P, K) / Size(K);
          Add(tab, r);
          if r <= 1 then Print("NONINC ", [ord, i, Size(K), r], "\n"); fi;
        fi;
      fi;
    od;
    if i mod 50 = 0 then Print("progress ", ord, " ", i, "\n"); fi;
  od;
  Print("ORDER ", ord, " idx ", [idx[1], idx[Length(idx)]], " class3=", n3, " class4=", n4, " total=", n3+n4, " ratios=", Collected(tab), "\n");
end;

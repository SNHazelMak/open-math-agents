# Test the "centralizer line" rule on all Case-2 configurations with M = N (IdGroup) at small orders.
# Rule: if C_M(D)D/D is a line v0 of M/D, then G_{v0} is not isomorphic to the other two G_v.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;

stats := rec();;
Bump := function(key) if IsBound(stats.(key)) then stats.(key) := stats.(key) + 1; else stats.(key) := 1; fi; end;;

TestGroup := function(P)
  local Ms, tt, maxsub, tr, N, M, D, G, ids, idN, cimg, v0, k, others, key, Cm;
  if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), x -> x mod 4 = 0) then return; fi;
  Ms := EvKernelsToC4(P);
  tt := EvTriples(P);
  maxsub := tt[1];
  for tr in tt[2] do
    N := tr[1];
    idN := IdGroup(N);
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      if IdGroup(M) <> idN then continue; fi;
      D := Intersection(M, N);
      G := List(tr[2], i -> maxsub[i]);
      ids := List(G, IdGroup);
      Cm := ClosureGroup(D, Centralizer(M, D));
      cimg := Size(Cm) / Size(D);
      if cimg = 2 then
        v0 := First([1..3], k -> IsSubset(G[k], Cm));
        others := Difference([1..3], [v0]);
        if ids[v0] = ids[others[1]] or ids[v0] = ids[others[2]] then
          key := "line_FAIL";
          Print("FAIL ", IdGroup(P), " N=", idN, " ids=", ids, " v0=", v0, "\n");
        elif ids[others[1]] = ids[others[2]] then key := "line_v0odd_othersEqual";
        else key := "line_v0odd_allDistinct"; fi;
      else
        if ids[1] = ids[2] and ids[2] = ids[3] then key := Concatenation("img", String(cimg), "_ALLEQUAL");
        elif ids[1] = ids[2] or ids[1] = ids[3] or ids[2] = ids[3] then key := Concatenation("img", String(cimg), "_2plus1");
        else key := Concatenation("img", String(cimg), "_distinct"); fi;
      fi;
      Bump(key);
    od;
  od;
end;;

for n in [32, 64] do
  for i in [1..NumberSmallGroups(n)] do TestGroup(SmallGroup(n, i)); od;
  Print("order ", n, " done: ", stats, "\n");
od;
t0 := Runtime();;
for i in [1..NumberSmallGroups(128)] do
  TestGroup(SmallGroup(128, i));
  if Runtime() - t0 > 420000 then Print("stopped at 128 #", i, "\n"); break; fi;
od;
Print("final: ", stats, "\n");
QUIT;

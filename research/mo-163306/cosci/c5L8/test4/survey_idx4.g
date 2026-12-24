Idx4 := function(P)
  local hom, A, subs, S, cyc, ele, X;
  hom := MaximalAbelianQuotient(P); A := Image(hom);
  subs := [];
  for S in MaximalSubgroups(A) do
    for X in MaximalSubgroups(S) do
      if not ForAny(subs, Y -> Y = X) then Add(subs, X); fi;
    od;
  od;
  cyc := []; ele := [];
  for S in subs do
    if IsCyclic(A/S) then Add(cyc, PreImage(hom, S)); else Add(ele, PreImage(hom, S)); fi;
  od;
  return [cyc, ele];
end;

SizeScreen([4000,24]);
LoadPackage("smallgrp");
CDmem := function(P)
  local subs, w, m;
  subs := Concatenation(List(ConjugacyClassesSubgroups(P), AsList));
  w := List(subs, A -> Size(A)*Size(Centralizer(P, A)));
  m := Maximum(w);
  return subs{Filtered([1..Length(subs)], i -> w[i] = m)};
end;
# T5: all maximal chains between any two comparable members have the same multiset of covering indices;
#     centralizer duality maps covers to covers of equal index.
cnt := rec(groups:=0, intervals:=0, fail:=0, dualfail:=0);
Chains := function(mem, cov, a, b)
  # all multisets of indices of maximal chains from a to b (indices into mem)
  local res, rec2, n;
  res := [];
  rec2 := function(x, acc)
    local y;
    if x = b then AddSet(res, SortedList(acc)); return; fi;
    for y in cov[x] do
      if IsSubset(mem[b], mem[y]) then rec2(y, Concatenation(acc, [Index(mem[y], mem[x])])); fi;
    od;
  end;
  rec2(a, []);
  return res;
end;
for n in [16,32,64] do
 for id in [1..NrSmallGroups(n)] do
  if n=64 and id mod 7 <> 0 then continue; fi;
  P := SmallGroup(n,id);
  if IsAbelian(P) then continue; fi;
  mem := CDmem(P); k := Length(mem);
  if k > 60 then continue; fi;
  cnt.groups := cnt.groups+1;
  lt := List([1..k], i -> Filtered([1..k], j -> j<>i and IsSubset(mem[j], mem[i])));
  cov := List([1..k], i -> Filtered(lt[i], j -> not ForAny(lt[i], l -> l<>j and IsSubset(mem[j], mem[l]))));
  for i in [1..k] do
    for j in cov[i] do
      ci := Position(mem, Centralizer(P, mem[i])); cj := Position(mem, Centralizer(P, mem[j]));
      if not (ci in cov[cj] and Index(mem[ci], mem[cj]) = Index(mem[j], mem[i])) then cnt.dualfail := cnt.dualfail+1; fi;
    od;
    for j in lt[i] do
      cnt.intervals := cnt.intervals+1;
      if Length(Chains(mem, cov, i, j)) <> 1 then cnt.fail := cnt.fail+1; Print("FAIL ",[n,id],"\n"); fi;
    od;
  od;
 od;
od;
Print("RESULT T5 ", cnt, "\n");
QUIT;

SizeScreen([4000,24]);
LoadPackage("smallgrp");
AllSubs := function(G) local cls; cls := ConjugacyClassesSubgroups(G); return Concatenation(List(cls, AsList)); end;
CDdata := function(Y, subsY)
  local subs, w, m, mem;
  subs := Filtered(subsY, A -> IsSubset(Y, A));
  w := List(subs, A -> Size(A)*Size(Centralizer(Y, A)));
  m := Maximum(w);
  mem := subs{Filtered([1..Length(subs)], i -> w[i] = m)};
  return rec(m := m, mem := mem);
end;
nt := 0; nfail := 0;
for n in [16, 32, 64] do
  for id in [1..NrSmallGroups(n)] do
    if n = 64 and id mod 7 <> 0 then continue; fi;
    G := SmallGroup(n, id);
    if IsAbelian(G) then continue; fi;
    subs := AllSubs(G);
    cg := CDdata(G, subs);
    for D in NormalSubgroups(G) do
      if Size(D) = n or Size(D) = 1 then continue; fi;
      cd := CDdata(D, subs);
      if cd.m <> cg.m then continue; fi;
      nt := nt + 1;
      HD := ClosureGroup(TrivialSubgroup(G), Concatenation(List(cd.mem, GeneratorsOfGroup)));
      KD := Intersection(cd.mem);
      iv := Filtered(cg.mem, A -> IsSubset(A, KD) and IsSubset(HD, A));
      if Set(iv) <> Set(cd.mem) then nfail := nfail + 1; Print("FAIL ", [n,id], "\n"); fi;
    od;
  od;
od;
Print("G1 interval lemma: tests=", nt, " failures=", nfail, "\n");
QUIT;

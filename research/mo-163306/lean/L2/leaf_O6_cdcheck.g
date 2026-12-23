SizeScreen([4000,24]);
LoadPackage("smallgrp");
CDdata := function(G)
  local subs, w, m, opt, H, K;
  subs := Concatenation(List(ConjugacyClassesSubgroups(G), Elements));
  w := List(subs, A -> Size(A)*Size(Centralizer(G, A)));
  m := Maximum(w);
  opt := subs{Filtered([1..Length(subs)], i -> w[i] = m)};
  H := Group(Concatenation(List(opt, GeneratorsOfGroup)), One(G));
  H := Subgroup(G, GeneratorsOfGroup(H));
  K := Centralizer(G, H);
  return rec(m := m, opt := opt, H := H, K := K);
end;
fails := 0; tests := 0;
for n in [16, 32, 64] do
  for i in [1..NrSmallGroups(n)] do
    Y := SmallGroup(n, i);
    if IsAbelian(Y) then continue; fi;
    dY := CDdata(Y);
    for XX in NormalSubgroups(Y) do
      if XX = Y or Size(XX) = 1 then continue; fi;
      dX := CDdata(XX);
      if dX.m <> dY.m then continue; fi;
      tests := tests + 1;
      ok := Centralizer(Y, dX.K) = dX.H and Centralizer(Y, dX.H) = dX.K
            and ForAll(dX.opt, A -> A in dY.opt)
            and Set(Filtered(dY.opt, A -> IsSubgroup(dX.H, A) and IsSubgroup(A, dX.K))) = Set(dX.opt)
            and IsSubgroup(dY.H, dX.H) and IsSubgroup(dX.K, dY.K);
      if not ok then fails := fails + 1; Print("FAIL ", [n,i], " ", Size(XX), "\n"); fi;
    od;
  od;
  Print("order ", n, " tests ", tests, " fails ", fails, "\n");
od;
QUIT;

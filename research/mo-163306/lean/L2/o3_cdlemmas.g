SizeScreen([4000,24]);
LoadPackage("smallgrp");
CDdata := function(G)
  local subs, w, m, mem;
  subs := List(ConjugacyClassesSubgroups(G), Elements);
  subs := Concatenation(subs);
  w := List(subs, A -> Size(A)*Size(Centralizer(G, A)));
  m := Maximum(w);
  mem := Filtered([1..Length(subs)], i -> w[i] = m);
  return rec(m := m, mem := subs{mem}, subs := subs);
end;
fails := 0; tests := 0; tests2 := 0;
for n in [16, 32] do
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, i);
    if IsAbelian(P) then continue; fi;
    dP := CDdata(P);
    # (ii) C(A meet B) = C(A)C(B) for members
    for A in dP.mem do for B in dP.mem do
      tests2 := tests2 + 1;
      if Centralizer(P, Intersection(A,B)) <> ClosureGroup(Centralizer(P,A), Centralizer(P,B)) then
        fails := fails + 1; Print("fail ii ", [n,i], "\n"); fi;
    od; od;
    # (i) interval lemma for normal Y with Y in C(Y) and m(Y)=m(P)
    for Y in NormalSubgroups(P) do
      if Size(Y) = Size(P) or Size(Y) = 1 then continue; fi;
      if Size(Y)*Size(Centre(Y)) <> dP.m then continue; fi;
      dX := CDdata(Y);
      if dX.m <> dP.m then continue; fi;   # then Y in C(Y) automatically
      tests := tests + 1;
      if Centralizer(P, Y) <> Centre(Y) then fails := fails + 1; Print("fail i-a ", [n,i], "\n"); fi;
      if Set(dX.mem) <> Set(Filtered(dP.mem, A -> IsSubset(Y, A) and IsSubset(A, Centre(Y)))) then
        fails := fails + 1; Print("fail i-b ", [n,i], "\n"); fi;
    od;
  od;
od;
Print("interval tests ", tests, " meet tests ", tests2, " fails ", fails, "\n");

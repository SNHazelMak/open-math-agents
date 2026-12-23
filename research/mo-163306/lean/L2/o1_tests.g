SizeScreen([4000,24]);
LoadPackage("smallgrp");
CDdata := function(X)
  local subs, w, m, fam;
  subs := Concatenation(List(ConjugacyClassesSubgroups(X), Elements));
  w := List(subs, A -> Size(A)*Size(Centralizer(X, A)));
  m := Maximum(w);
  fam := Set(Filtered([1..Length(subs)], i -> w[i] = m), i -> subs[i]);
  return [m, fam];
end;
Omega1Z := G -> Subgroup(G, Filtered(Elements(Centre(G)), z -> z^2 = One(G)));
# T1: H = D<x>, [H:D]=2, [S:C_S(x)] >= 4, S = Omega1 Z(D)  ==>  m(H)=m(D) and C(H)=C(D)
t1 := 0; f1 := 0;
for n in [16, 32] do
  for i in [1..NrSmallGroups(n)] do
    H := SmallGroup(n, i);
    for D in MaximalSubgroups(H) do
      x := First(Elements(H), y -> not y in D);
      S := Omega1Z(D);
      if Index(S, Centralizer(S, x)) >= 4 then
        t1 := t1 + 1;
        a := CDdata(H); b := CDdata(D);
        if a[1] <> b[1] or a[2] <> b[2] then f1 := f1 + 1; Print("T1 FAIL ", [n,i], "\n"); fi;
      fi;
    od;
  od;
od;
Print("T1 tested=", t1, " failures=", f1, "\n");
# T2: K abelian normal, N normal, m with [K,N] <= C_K(m), [K,m] <= Z(P):  [K,<N,m>] = [K,N][K,m], [K,G,G] = [K,N,N]
t2 := 0; f2 := 0;
for n in [32, 64] do
  for i in [1..NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    nor := NormalSubgroups(P);
    Ks := Filtered(nor, IsAbelian);
    for K in Ks do for N in nor do
      KN := CommutatorSubgroup(K, N);
      for m in List(ConjugacyClasses(P), Representative) do
        if ForAll(GeneratorsOfGroup(KN), k -> k*m = m*k) and IsSubset(Centre(P), CommutatorSubgroup(K, Group(m))) and not m in N then
          t2 := t2 + 1;
          G := ClosureGroup(N, m);
          KG := CommutatorSubgroup(K, G);
          if KG <> ClosureGroup(KN, CommutatorSubgroup(K, Group(m))) or CommutatorSubgroup(KG, G) <> CommutatorSubgroup(KN, N) then
            f2 := f2 + 1; Print("T2 FAIL ", [n,i], "\n");
          fi;
        fi;
      od;
    od; od;
  od;
od;
Print("T2 tested=", t2, " failures=", f2, "\n");
QUIT;


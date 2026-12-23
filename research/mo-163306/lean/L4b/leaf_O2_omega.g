# L4b leaf_O2: screen of the element-level inputs of Lemma Omega (draft section 2).
# For every Case-2 marking (P, M, N): M, N normal, P/M cyclic of order 4,
# P/N Klein, MN = P (no M ~ N assumed), with K = the index-2 subgroup above M,
# D = M cap N, check
#  (S1) every involution of P lies in K;
#  (S2) every g outside K has g^2 in (N cap K) \ D;
#  (S3) for every normal H <= K with HN = P, writing F = H cap N and G_i the
#       three maximal subgroups above N: <Omega1(N)>H <= <Omega1(G_i)>H <= K.
SizeScreen([4000,24]);
LoadPackage("smallgrp");
markings := 0; bad := 0; hchecks := 0;
Om := X -> Subgroup(X, Filtered(Elements(X), g -> Order(g) <= 2));
for n in [16, 32, 64] do
  for k in [1..NrSmallGroups(n)] do
    P := SmallGroup(n, k);
    nor := NormalSubgroups(P);
    Ms := Filtered(nor, X -> Index(P, X) = 4 and IsCyclic(P/X));
    Ns := Filtered(nor, X -> Index(P, X) = 4 and not IsCyclic(P/X) and IsAbelian(P/X));
    for M in Ms do for N in Ns do
      if Size(ClosureGroup(M, N)) <> n then continue; fi;
      markings := markings + 1;
      K := First(MaximalSubgroups(P), X -> IsSubset(X, M));
      D := Intersection(M, N); NKa := Intersection(N, K);
      if not IsSubset(K, Om(P)) then bad := bad + 1; Print("BAD S1 ", [n,k], "\n"); fi;
      for g in Elements(P) do
        if not g in K and (not g^2 in NKa or g^2 in D) then
          bad := bad + 1; Print("BAD S2 ", [n,k], "\n"); break;
        fi;
      od;
      Gs := Filtered(MaximalSubgroups(P), X -> IsSubset(X, N));
      for H in Filtered(nor, X -> IsSubset(K, X) and Size(ClosureGroup(X, N)) = n) do
        hchecks := hchecks + 1;
        SN := ClosureGroup(H, Om(N));
        for G in Gs do
          SG := ClosureGroup(H, Om(G));
          if not (IsSubset(SG, SN) and IsSubset(K, SG)) then
            bad := bad + 1; Print("BAD S3 ", [n,k], "\n");
          fi;
        od;
      od;
    od; od;
  od;
  Print("order ", n, ": markings ", markings, " H-checks ", hchecks, " bad ", bad, "\n");
od;
QUIT;

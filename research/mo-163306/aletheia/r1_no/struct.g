SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Prof := H -> Collected(List(AsList(H), Order));;
Chk := function(n, ids)
  local id, P, Phi, Ns, Ms, N, M, D, K, Gs, hN, G, bad, nc1, nc2, minOrd, m, ok;
  bad := 0; nc1 := 0; nc2 := 0;
  for id in ids do
    P := SmallGroup(n, id);
    Phi := FrattiniSubgroup(P);
    Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);
    if Ms = [] then continue; fi;
    Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);
    for N in Ns do
      hN := NaturalHomomorphismByNormalSubgroup(P, N);
      Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
      for M in Ms do
        if M = N or Size(M) <> Size(N) then continue; fi;
        D := Intersection(M, N); K := ClosureGroup(M, Phi);
        if IsSubgroup(K, N) then
          nc1 := nc1 + 1;
          ok := Index(P, D) = 8 and IdGroup(P/D) = [8,2] and K in Gs;
          for G in Filtered(Gs, G -> G <> K) do
            ok := ok and IsCyclic(G/D) and ForAll(Difference(AsList(G), AsList(N)), x -> x^2 in N and not x^2 in D);
          od;
          if not ok then bad := bad + 1; Print("BAD1 ", [n,id], "\n"); fi;
        else
          nc2 := nc2 + 1;
          ok := Index(P, D) = 16 and IdGroup(P/D) = [16,10] and IsCyclic(N/D) and IsElementaryAbelian(M/D) and not K in Gs and ClosureGroup(M,N) = P;
          # Case 2 necessary-condition lemma (unconditional part): Omega below 2^m inside D needs no iso; check squares of x outside K land in N\D
          ok := ok and ForAll(Difference(AsList(P), AsList(K)), x -> x^2 in N and not x^2 in D);
          if not ok then bad := bad + 1; Print("BAD2 ", [n,id], "\n"); fi;
        fi;
      od;
    od;
  od;
  Print("STRUCT ", n, " case1=", nc1, " case2=", nc2, " bad=", bad, "\n");
end;;
Chk(16, [1..14]); Chk(32, [1..51]); Chk(64, [1..267]);
QUIT;

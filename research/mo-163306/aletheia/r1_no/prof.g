SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Prof := H -> Collected(List(AsList(H), Order));;
RunOrder := function(n)
  local nr, id, P, Phi, Ns, Ms, N, M, hN, Q, Gs, pN, pM, K, c1, pG, i, cnt, prof;
  cnt := rec(case1:=0, case1bad:=0, case2:=0, case2allG:=0, case2pairs:=0, iso:=0);
  nr := NrSmallGroups(n);
  for id in [1..nr] do
    P := SmallGroup(n, id);
    Phi := FrattiniSubgroup(P);
    Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);
    if Ms = [] then continue; fi;
    Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);
    prof := List(Ms, Prof);
    for N in Ns do
      pN := Prof(N);
      if not pN in prof then continue; fi;
      hN := NaturalHomomorphismByNormalSubgroup(P, N);
      Q := Image(hN);
      Gs := List(MaximalSubgroups(Q), S -> PreImage(hN, S));
      pG := List(Gs, Prof);
      for i in [1..Length(Ms)] do
        M := Ms[i];
        if prof[i] <> pN then continue; fi;
        K := ClosureGroup(M, Phi);
        if IsSubgroup(K, N) then
          cnt.case1 := cnt.case1 + 1;
          # lemma: Prof(K) differs from the profiles of the other two overgroups
          if ForAny(Gs, G -> G <> K and Prof(G) = Prof(K)) then
            cnt.case1bad := cnt.case1bad + 1;
            Print("CASE1COUNTEREX ", [n,id], "\n");
          fi;
        else
          cnt.case2 := cnt.case2 + 1;
          if pG[1] = pG[2] and pG[2] = pG[3] then
            cnt.case2allG := cnt.case2allG + 1;
            Print("CASE2ALLPROF ", [n,id], " iso(M,N)=", IdGroup(M)=IdGroup(N), "\n");
          elif pG[1]=pG[2] or pG[2]=pG[3] or pG[1]=pG[3] then
            cnt.case2pairs := cnt.case2pairs + 1;
          fi;
        fi;
      od;
    od;
  od;
  Print("ORDER ", n, " ", cnt, "\n");
end;;
for n in [8,16,32,64,128] do RunOrder(n); od;
QUIT;

# leaf_O7 L9 screen: common-module transfer lemma (Lemma U).
# For P of order 2^n, N normal with P/N ~ C2^2, C abelian normal in P with C <= N,
# k in P\N centralizing C, G = N<k>:  [C,_m G] = [C,_m N] (m=1..4) and
# U_i(C;G) = U_i(C;N) (upper socle of C under G resp. N), and
# [L,G]=[L,N] for L = C_C(Phi(N)), C_C(N'), C_C(Z2(N) cap C).
SizeScreen([4000,24]);
LoadPackage("smallgrp");
iter := function(A, X, m) local B, i; B := A; for i in [1..m] do B := CommutatorSubgroup(B, X); od; return B; end;
socle := function(C, X, i) return Filtered(Elements(C), c -> IsTrivial(iter(Subgroup(Parent(C),[c]), X, i)) ); end;
fails := 0; tests := 0;
for n in [4,5,6] do
  for id in [1..NumberSmallGroups(2^n)] do
    P := SmallGroup(2^n, id);
    if IsAbelian(P) then continue; fi;
    for Nc in NormalSubgroups(P) do
      if Index(P, Nc) <> 4 or not IsElementaryAbelian(P/Nc) then continue; fi;
      Ns := Filtered(NormalSubgroups(P), C -> IsSubgroup(Nc, C) and IsAbelian(C) and Size(C) > 1);
      for C in Ns do
        ks := Filtered(GeneratorsOfGroup(Centralizer(P, C)), x -> not x in Nc);
        if ks = [] then
          ks := Filtered(Elements(Centralizer(P, C)), x -> not x in Nc);
          if ks = [] then continue; fi;
          ks := [ks[1]];
        fi;
        k := ks[1];
        G := ClosureGroup(Nc, k);
        tests := tests + 1;
        for m in [1..4] do
          if iter(C, G, m) <> iter(C, Nc, m) then fails := fails + 1; Print("FAIL iter ", [2^n,id,m], "\n"); fi;
        od;
        for i in [1..2] do
          if Set(socle(C, G, i)) <> Set(socle(C, Nc, i)) then fails := fails + 1; Print("FAIL socle ", [2^n,id,i], "\n"); fi;
        od;
        for L in [Centralizer(C, FrattiniSubgroup(Nc)), Centralizer(C, DerivedSubgroup(Nc))] do
          if CommutatorSubgroup(L, G) <> CommutatorSubgroup(L, Nc) then fails := fails + 1; Print("FAIL L ", [2^n,id], "\n"); fi;
        od;
      od;
    od;
    if Runtime() > 400000 then break; fi;
  od;
  Print("order ", 2^n, " tests so far ", tests, " fails ", fails, "\n");
  if Runtime() > 400000 then Print("runtime cap at order ", 2^n, "\n"); break; fi;
od;
Print("TOTAL tests ", tests, " fails ", fails, "\n");
QUIT;

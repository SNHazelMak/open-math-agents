SizeScreen([4000,24]);
LoadPackage("smallgrp");
# Lemma G4: G = N<b>, N normal index 2, b in abelian normal A, [b,N,N,N]=1 => gamma4(G)=gamma4(N).
# Lemma QF: B abelian normal, b in B\N, [B,N]<=T0, [T0,N]<=Z, T0^2<=Z, |Z|=2 central => [B,Phi(N)]<=Z.
tests:=0; fails:=0; hits:=0;
for n in [32,64,128] do
  nr:=NumberSmallGroups(n);
  for i in [1..nr] do
    if n=128 and i mod 7<>0 then continue; fi;
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    mx:=Filtered(MaximalSubgroupClassReps(G),x->IsNormal(G,x));
    ab:=Filtered(List(NormalSubgroups(G)),x->IsAbelian(x) and Size(x)>1);
    for N in mx do
      g4N:=LowerCentralSeries(N); 
      gN:=function(k) if k<=Length(g4N) then return g4N[k]; else return TrivialSubgroup(G); fi; end;
      for A in ab do
        if IsSubset(N,A) then continue; fi;
        bs:=Filtered(AsList(A),x->not x in N);
        for b in bs{[1..Minimum(2,Length(bs))]} do
          tests:=tests+1;
          c:=CommutatorSubgroup(CommutatorSubgroup(CommutatorSubgroup(Subgroup(G,[b]),N),N),N);
          if Size(c)=1 then
            hits:=hits+1;
            L:=LowerCentralSeries(G);
            g4G:=function(k) if k<=Length(L) then return L[k]; else return TrivialSubgroup(G); fi; end;
            if g4G(4)<>gN(4) then fails:=fails+1; Print("FAIL G4 ",[n,i],"\n"); fi;
          fi;
        od;
      od;
    od;
  od;
  Print(n," tests=",tests," hits=",hits," fails=",fails,"\n");
od;
QUIT;

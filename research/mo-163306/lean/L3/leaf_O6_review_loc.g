SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
tested:=0;; fails:=0;; t0:=Runtime();;
for n in [16,32,64] do
  for i in [1..NrSmallGroups(n)] do
    if Runtime()-t0 > 400000 then break; fi;
    G:=SmallGroup(n,i);
    if IsAbelian(G) then continue; fi;
    S:=List(ConjugacyClassesSubgroups(G),Elements);; S:=Concatenation(S);
    w:=List(S,X->Size(X)*Size(Centralizer(G,X)));
    m:=Maximum(w);
    H:=Group(Concatenation(List(Filtered([1..Length(S)],j->w[j]=m),j->GeneratorsOfGroup(S[j]))),One(G));
    K:=Centralizer(G,H);
    if not IsElementaryAbelian(K) then continue; fi;
    elist:=Filtered(S,X->IsElementaryAbelian(X));
    a:=Maximum(List(elist,Size));
    L:=Filtered(elist,X->Size(X)=a);
    tested:=tested+1;
    if not ForAll(L,Q->IsSubset(H,Q) and IsSubset(Q,K)) then fails:=fails+1; Print("FAIL ",[n,i],"\n"); fi;
  od;
od;
Print("localization tested=",tested," fails=",fails,"\n");
QUIT;

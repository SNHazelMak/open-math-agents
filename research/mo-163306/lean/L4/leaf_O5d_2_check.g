SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Screens the r = 1 specific steps of leaf_O5d_2_draft.md section 1.
# T1: pairwise replacement inequality with per-pair cost/gain hypothesis (general).
# T2: global O5 replacement hypotheses => m(M) = m(D); plus, when H_M D = M,
#     H_M meet D = H_D and K_D = K_M S.
# T3: index-two version (G, N, W): W not central in G => m(G) = m(N).

Omega1Z := function(X) local Z; Z:=Centre(X);
  return Subgroup(Z, Filtered(Elements(Z), z->z^2=One(X))); end;;

CDData := function(X)
  local reps,w,m,mem,H;
  reps:=List(ConjugacyClassesSubgroups(X),Representative);
  w:=List(reps,A->Size(A)*Size(Centralizer(X,A)));
  m:=Maximum(w);
  mem:=reps{Filtered([1..Length(reps)],i->w[i]=m)};
  H:=NormalClosure(X,Subgroup(X,Concatenation(Concatenation(List(mem,GeneratorsOfGroup)),[One(X)])));
  return rec(m:=m,H:=H,K:=Centralizer(X,H),reps:=reps);
end;;

t1:=0; t1f:=0; t1nt:=0; t2:=0; t2f:=0; t2plane:=0; t2pf:=0; t3:=0; t3f:=0;

for n in [16,32,64] do
  for id in [1..NumberSmallGroups(n)] do
    M:=SmallGroup(n,id);
    if IsAbelian(M) then continue; fi;
    cdM:=CDData(M);
    # T3: index-2 subgroups
    for N in Filtered(MaximalSubgroups(M),x->Index(M,x)=2) do
      W:=Omega1Z(N);
      if not IsSubset(Centre(M),W) then
        t3:=t3+1;
        if CDData(N).m<>cdM.m then t3f:=t3f+1; Print("T3 FAIL ",[n,id],"\n"); fi;
      fi;
    od;
    for D in NormalSubgroups(M) do
      if Index(M,D)<>4 or not IsElementaryAbelian(M/D) then continue; fi;
      S:=Omega1Z(D);
      cost:=Y->Index(Y,Intersection(Y,D));
      gain:=Y->Index(S,Centralizer(S,Y));
      # T1: pairs (B, C_M(B)) over class reps
      for B in cdM.reps do
        Ecent:=Centralizer(M,B);
        if gain(B)>=cost(B) and gain(Ecent)>=cost(Ecent) then
          t1:=t1+1;
          if cost(B)*cost(Ecent)>1 then t1nt:=t1nt+1; fi;
          if Size(ClosureGroup(Intersection(B,D),S))*Size(ClosureGroup(Intersection(Ecent,D),S))
             < Size(B)*Size(Ecent) then t1f:=t1f+1; Print("T1 FAIL ",[n,id],"\n"); fi;
        fi;
      od;
      # T2: global hypotheses
      if ForAll(Filtered(Elements(M),x->not x in D), x->Centralizer(S,x)<>S)
         and Index(S,Centralizer(S,M))>=4 then
        t2:=t2+1;
        cdD:=CDData(D);
        if cdD.m<>cdM.m then t2f:=t2f+1; Print("T2 FAIL m ",[n,id],"\n");
        elif ClosureGroup(cdM.H,D)=M then
          t2plane:=t2plane+1;
          if Intersection(cdM.H,D)<>cdD.H or ClosureGroup(cdM.K,S)<>cdD.K then
            t2pf:=t2pf+1; Print("T2 FAIL plane ",[n,id],"\n"); fi;
        fi;
      fi;
    od;
  od;
  Print("order ",n,": T1 tests=",t1," nontrivial-cost=",t1nt," fails=",t1f,
        " | T2 tests=",t2," fails=",t2f," plane=",t2plane," planefails=",t2pf,
        " | T3 tests=",t3," fails=",t3f,"\n");
od;
QUIT;

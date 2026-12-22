## draft_2 sanity checks of the structural lemmas used in Section 4 (Theorems 8, 9).
## Ranges over Case-2 configurations (P,M,N) with |M|=|N| (isomorphism NOT required),
## since the lemmas checked here do not use M ~ N.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check := function(ok,msg) if not ok then Print("FAIL ",msg,"\n"); Error("assertion failed"); fi; end;;
cnt := rec(pairs:=0, Dab:=0, Fcyc_J1:=0, klein_E:=0, outsideK:=0);;
TestCfg := function(P,M,N)
  local D,H,F,J,R,K,t,V,u,G,A,c,e,a,f,T,g3M,g3N,PP,x,d;
  D:=Intersection(M,N); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
  J:=Intersection(H,F); R:=ClosureGroup(H,F); PP:=DerivedSubgroup(P);
  t:=First(GeneratorsOfGroup(N),g->not g^2 in D);
  if t=fail then t:=First(N,g->not g^2 in D); fi;
  K:=ClosureGroup(M,t^2);
  Check(IsSubset(R,CommutatorSubgroup(D,P)),"[D,P]<=R");
  Check(IsSubset(R,DerivedSubgroup(K)),"K'<=R");
  Check(IsSubset(J,DerivedSubgroup(D)),"D'<=J");
  V:=Filtered(List(RightCosets(M,D),Representative),u->not u in D);
  for u in V do
    G:=ClosureGroup(N,u); A:=DerivedSubgroup(G); c:=Comm(u,t);
    Check(c^2 in R,"c^2 in R");
    Check(IsSubset(A,ClosureGroup(F,c)) and IsSubset(ClosureGroup(R,c),A),"sandwich");
    if IsAbelian(D) then
      Check(A=ClosureGroup(ClosureGroup(F,CommutatorSubgroup(D,Group(u))),c),"A_v formula");
      Check(Set(List(D,d->Comm(d,t)))=AsSet(F),"F=[D,t]");
    fi;
  od;
  if IsAbelian(D) then cnt.Dab:=cnt.Dab+1; fi;
  # elements outside K square into N\D
  for x in Filtered(List(RightCosets(P,D),Representative),x->not x in K) do
    Check(x^2 in N and not x^2 in D,"outside K");
  od;
  cnt.outsideK:=cnt.outsideK+1;
  if Size(J)=1 then
    Check(IsTrivial(CommutatorSubgroup(H,N)) and IsTrivial(CommutatorSubgroup(F,M)),"[H,N]=[F,M]=1");
    if IsCyclic(F) and Size(F)>=4 then
      e:=Size(F); f:=MinimalGeneratingSet(F)[1];
      a:=First([1..e],a->f^t=f^a);
      Check((1+a)*(1+a^2) mod e=0,"congruence");
      cnt.Fcyc_J1:=cnt.Fcyc_J1+1;
    fi;
  fi;
  if Size(H)=4 and Size(F)=4 and IsElementaryAbelian(H) and IsElementaryAbelian(F)
     and Size(J)>1 and not IsTrivial(CommutatorSubgroup(H,M))
     and not IsTrivial(CommutatorSubgroup(F,N)) then
    g3M:=CommutatorSubgroup(H,M); g3N:=CommutatorSubgroup(F,N);
    Check(g3M=g3N and Size(g3M)=2,"gamma3 equal");
    T:=g3M;
    Check(CommutatorSubgroup(R,P)=T and IsSubset(Centre(P),T),"[R,P]=T central");
    for u in V do
      G:=ClosureGroup(N,u); A:=LowerCentralSeries(G);
      Check(IsSubset(A[3],T) and IsSubset(R,A[3]),"T<=g3<=R");
      if Length(A)>=4 then Check(IsSubset(T,A[4]),"g4<=T"); fi;
    od;
    cnt.klein_E:=cnt.klein_E+1;
  fi;
  cnt.pairs:=cnt.pairs+1;
end;;
RunN := function(n,ids)
  local i,P,ns,Ms,Ns,M,N;
  for i in ids do
    P:=SmallGroup(n,i);
    if RankPGroup(P)>=3 and not IsAbelian(P) then
      ns:=NormalSubgroups(P);
      Ms:=Filtered(ns,M->Index(P,M)=4 and IsCyclic(FactorGroup(P,M)));
      Ns:=Filtered(ns,N->Index(P,N)=4 and IsSubset(N,FrattiniSubgroup(P)));
      for M in Ms do for N in Ns do
        if Size(ClosureGroup(M,N))=n then TestCfg(P,M,N); fi;
      od; od;
    fi;
  od;
  Print("n=",n," ",cnt,"\n");
end;;
RunN(32,[1..NrSmallGroups(32)]);
RunN(64,[1..NrSmallGroups(64)]);
RunN(128,Filtered([1..NrSmallGroups(128)],i->i mod 9=0));
QUIT;

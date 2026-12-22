## Round 6 NO: R6Test Lemmas 2-6 of draft_1 on the near-miss amalgams (all Case-2 markings with
## equal evaluator invariants; isomorphism of M,N NOT assumed by the lemmas).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
Read("../../evolve/evaluate.g");;
Check := function(ok,msg) if not ok then Print("FAIL ",msg,"\n"); Error("assertion failed"); fi; end;;
Om := G->Agemo(G,2);;
R6Test := function(name)
  local P,X,Ms,inv,tt,tr,j,M,N,D,H,F,T,R,t,lifts,u,G,A,c,S,L,maxs,Psi,info,cx,cy,cxy,nmark,dd,res;
  Read(Concatenation("../../evolve/cands/",name,".g"));
  P:=Candidate(); X:=DerivedSubgroup(P);
  Ms:=EvKernelsToC4(P); inv:=List(Ms,EvInv); tt:=EvTriples(P); nmark:=0; res:=[];
  for tr in tt[2] do
    N:=tr[1]; if IsAbelian(N) then continue; fi;
    for j in Positions(inv,EvInv(N)) do
      M:=Ms[j]; if ClosureGroup(M,N)<>P then continue; fi;
      D:=Intersection(M,N); H:=DerivedSubgroup(M); F:=DerivedSubgroup(N);
      if IsCyclic(H) or Size(H)/Size(FrattiniSubgroup(H))<>4 then continue; fi;
      T:=FrattiniSubgroup(H);
      if T<>FrattiniSubgroup(F) then Add(res,"PhiH<>PhiF"); continue; fi;
      nmark:=nmark+1; R:=ClosureGroup(H,F);
      Check(IsSubset(T,CommutatorSubgroup(X,R)),"[X,R]<=T");
      Check(Om(R)=T,"Agemo(R)=T");
      t:=First(GeneratorsOfGroup(N),g->not g^2 in D);
      if t=fail then t:=First(N,g->not g^2 in D); fi;
      lifts:=Filtered(List(RightCosets(M,D),Representative),u->not u in D);
      info:=[];
      for u in lifts do
        G:=ClosureGroup(N,u); A:=DerivedSubgroup(G); c:=Comm(u,t); S:=Om(A);
        Check(S=ClosureGroup(T,c^2),"Agemo(A_v)=T<c^2>");
        for dd in List([1..4],i->Random(D)) do
          Check(c^2/(Comm(u*dd,t)^2) in T,"phi lift");
        od;
        maxs:=MaximalSubgroups(G);
        for L in Filtered(maxs,L->IsSubset(L,D)) do
          Check(IsSubset(R,DerivedSubgroup(L)),"L'<=R for L>=D");
          Check(IsSubset(T,Om(DerivedSubgroup(L))),"Agemo(L')<=T");
        od;
        Psi:=Group(Concatenation(List(maxs,L->GeneratorsOfGroup(Om(DerivedSubgroup(L))))),One(P));
        if RankPGroup(G)=2 then Check(Psi=T,"Psi=T when d(G)=2"); fi;
        Add(info,[RankPGroup(G),Index(S,T),IsCyclic(S),IsSubset(Centre(G),S),IsAbelian(A),Psi=T]);
      od;
      cx:=Comm(lifts[1],t); cy:=Comm(lifts[2],t); cxy:=Comm(lifts[1]*lifts[2],t);
      Check(cxy^2/(cx^2*cy^2*Comm(cy,cx)) in T,"quadratic");
      Add(res,[Size(T),info]);
    od;
  od;
  Print(name," |P|=",Size(P)," tested=",nmark," summary=",Collected(res),"\n");
end;;
for nm in ["g9_A1","g10_B2","g9_B1","g10_A1"] do R6Test(nm); od;
QUIT;

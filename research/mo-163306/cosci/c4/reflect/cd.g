SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Candidate:=fail;;
ROOT:="/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/";;
Read(Concatenation(ROOT,"evolve/evaluate.g"));;
St:=rec();;
Inc:=function(k) if IsBound(St.(k)) then St.(k):=St.(k)+1; else St.(k):=1; fi; end;;
Viol:=function(tag,n,i,data) local k; k:=Concatenation("VIOL_",tag); Inc(k);
  if St.(k)<=6 then Print("VIOL ",tag," ",n," ",i," ",data,"\n"); fi; end;;
B1:=X->Omega(Centre(X),2,1);;
# Chermak-Delgado data: [m, list of members, H (greatest), K (least)]
CD:=function(X)
  local cls,best,mem,c,A,w,H,K;
  cls:=ConjugacyClassesSubgroups(X);
  best:=0; mem:=[];
  for c in cls do
    A:=Representative(c); w:=Size(A)*Size(Centralizer(X,A));
    if w>best then best:=w; mem:=[c]; elif w=best then Add(mem,c); fi;
  od;
  mem:=Concatenation(List(mem,AsList));
  H:=mem[1]; K:=mem[1];
  for A in mem do H:=ClosureGroup(H,A); K:=Intersection(K,A); od;
  return [best,mem,H,K];
end;;

ScreenCD:=function(P,n,i)
  local tr,r,N,G,cN,cG,cP,ok,X,Ms,M,cM,D,b;
  if IsAbelian(P) then return; fi;
  tr:=EvTriples(P);
  Ms:=EvKernelsToC4(P);
  cP:=fail;
  for r in tr[2] do
    N:=r[1]; G:=tr[1]{r[2]};
    cN:=CD(N); cG:=List(G,CD);
    # H2 local lemma
    if ForAll(cG,c->c[1]=cN[1] and c[3]=cN[3]) then
      Inc("H2_cond");
      if cP=fail then cP:=CD(P); fi;
      if cP[1]<>cN[1] then Viol("H2m",n,i,[cP[1],cN[1]]); fi;
      if not ForAll(cP[2],X->IsSubset(N,X) or Size(ClosureGroup(N,X))=Size(P)) then Viol("H2line",n,i,[cP[1],cN[1]]); fi;
    fi;
    # H10: Case-2 markings with M ~ N
    if Length(Ms)=0 or IsAbelian(N) then continue; fi;
    for M in Ms do
      if Size(ClosureGroup(M,N))<>Size(P) then continue; fi;
      if Size(M)<=256 and IdGroup(M)<>IdGroup(N) then continue; fi;
      Inc("MN");
      D:=Intersection(M,N);
      if Centralizer(P,N)<>Centre(N) then continue; fi;
      if not (IsSubset(D,B1(M)) and IsSubset(D,B1(N))) then continue; fi;
      Inc("H10_guard");
      b:=List(cG,c->Size(c[3])/Size(cN[3]));
      if ForAll(cG,c->c[3]=cN[3] and c[1]=cN[1]) then
        Inc("H10_b1");
        cM:=CD(M);
        if cM[4]<>cN[4] then Viol("H10",n,i,[Size(cM[4]),Size(cN[4]),List(cG,c->c[1]),cN[1],cM[1]]); else Inc("H10_KMeqKN"); fi;
      else Inc("H10_bnot1"); fi;
    od;
  od;
end;;

ScreenCDRange:=function(n,ids,cap)
  local st,i,P;
  st:=Runtime();
  for i in ids do
    if Runtime()-st>cap then Print("CAP reached at ",n," ",i,"\n"); break; fi;
    P:=SmallGroup(n,i);
    ScreenCD(P,n,i);
  od;
  Print("DONE CD order ",n," cpu ",Runtime()-st," stats ",St,"\n");
end;;


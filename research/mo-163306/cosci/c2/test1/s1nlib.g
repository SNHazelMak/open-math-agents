Read("cosci/c2/test1/rootlib.g");;
# S1: order-256 groups where some N has three isomorphic overgroups (search/out TRIPLE list).
# For every such N and every Case-2 C4-kernel M, compare M and N by EvInv, RtSig, RtTree.
S1Run:=function(ids,w,W,cap,ord)
 local st,v,i,P,t,Ms,r,N,G,M,stat,el,ok,rn,tn,en;
 st:=Runtime();v:=0;stat:=rec(markN:=0,mark:=0,elig:=0,ev:=0,rs:=0,rt:=0,evrs:=0,eligrs:=0,eligevrs:=0,ex:=[]);
 for i in ids{Filtered([1..Length(ids)],k->k mod W=w)} do
  if Runtime()-st>cap then Print("CAP reached\n");break;fi;
  P:=SmallGroup(ord,i);v:=v+1; if v mod 25=0 then Print("PROGRESS ",v," ",[stat.mark,stat.elig,stat.ev,stat.rs,stat.eligrs]," ",Runtime()-st,"\n");fi;
  t:=EvTriples(P);Ms:=fail;
  for r in t[2] do
   N:=r[1];G:=t[1]{r[2]};
   if Length(Set(G,IdGroup))>1 then continue;fi;
   stat.markN:=stat.markN+1;
   if Ms=fail then Ms:=EvKernelsToC4(P);fi;
   el:=not IsAbelian(N) and Centralizer(P,N)=Centre(N) and Faithful(N,G);
   rn:=RtSig(N);tn:=RtTree(N);en:=EvInv(N);
   for M in Filtered(Ms,M->CaseTwo(P,M,N)) do
    stat.mark:=stat.mark+1;
    if el then stat.elig:=stat.elig+1;fi;
    ok:=[EvInv(M)=en,RtSig(M)=rn,RtTree(M)=tn];
    if ok[1] then stat.ev:=stat.ev+1;fi;
    if ok[2] then stat.rs:=stat.rs+1;fi;
    if ok[3] then stat.rt:=stat.rt+1;fi;
    if ok[1] and ok[2] then stat.evrs:=stat.evrs+1;fi;
    if el and ok[2] then stat.eligrs:=stat.eligrs+1;fi;
    if el and ok[1] and ok[2] then stat.eligevrs:=stat.eligevrs+1;
      if Length(stat.ex)<20 then Add(stat.ex,[i,Position(t[2],r),Position(Ms,M),IdGroup(M),IdGroup(N),ok[3]]);fi;fi;
   od;
  od;
 od;
 Print("S1 worker ",w,"/",W," visited ",v," groups, time ",Runtime()-st,"\n",stat,"\n");
end;;

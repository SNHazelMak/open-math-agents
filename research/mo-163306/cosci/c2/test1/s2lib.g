Read("cosci/c2/test1/rootlib.g");;
# S2: order-256 groups with some C4-kernel isomorphic to some C2^2-kernel (search/out PAIR list).
# Eligible Case-2 markings: M ~ N (IdGroup), N nonabelian, C_P(N)=Z(N), equal G^ab.
# Compare the three G_v by EvInv, RtSig, RtTree, IdGroup.
S2Run:=function(ids,w,W,cap)
 local st,v,i,P,t,Ms,r,N,G,L,stat,f,k,idN;
 st:=Runtime();v:=0;stat:=rec(mark:=0,faith:=0,ev:=0,rs:=0,rt:=0,iso2:=0,evrs:=0,faithrs:=0,ex:=[]);
 for i in ids{Filtered([1..Length(ids)],k->k mod W=w)} do
  if Runtime()-st>cap then Print("CAP reached\n");break;fi;
  P:=SmallGroup(256,i);v:=v+1;
  if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue;fi;
  t:=EvTriples(P);Ms:=fail;
  for r in t[2] do
   N:=r[1];
   if IsAbelian(N) or Centralizer(P,N)<>Centre(N) then continue;fi;
   G:=t[1]{r[2]};
   if Length(Set(G,AbelianInvariants))>1 then continue;fi;
   if Ms=fail then Ms:=EvKernelsToC4(P);fi;
   idN:=IdGroup(N);
   L:=Number(Ms,M->CaseTwo(P,M,N) and IdGroup(M)=idN);
   if L=0 then continue;fi;
   stat.mark:=stat.mark+L;
   f:=Faithful(N,G);
   if f then stat.faith:=stat.faith+L;fi;
   k:=[Length(Set(G,EvInv))=1,Length(Set(G,RtSig))=1,0,Length(Set(G,IdGroup))];
   if k[2] then k[3]:=Length(Set(G,RtTree))=1;fi;
   if k[1] then stat.ev:=stat.ev+L;fi;
   if k[2] then stat.rs:=stat.rs+L;
     if Length(stat.ex)<20 then Add(stat.ex,[i,Position(t[2],r),f,k]);fi;fi;
   if k[3]=true then stat.rt:=stat.rt+L;fi;
   if k[4]<=2 then stat.iso2:=stat.iso2+L;fi;
   if k[1] and k[2] then stat.evrs:=stat.evrs+L;fi;
   if f and k[2] then stat.faithrs:=stat.faithrs+L;fi;
  od;
 od;
 Print("S2 worker ",w,"/",W," visited ",v," groups, time ",Runtime()-st,"\n",stat,"\n");
end;;

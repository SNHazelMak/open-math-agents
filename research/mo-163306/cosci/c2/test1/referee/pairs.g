SizeScreen([4000,24]);;
Read("cosci/c2/test1/rootlib.g");;
# Build N only after comparing the abelianizations of the three overgroups.
Pairs:=function(n,ids,limit)
 local st,v,ct,iso2,faith,es,rs,weak,wmark,i,P,phi,A,d,pc,forms,groups,f,b,ab,j,k,l,G,N,Ms,M,L,sig,e,dual,sg,hit;
 st:=Runtime();v:=0;ct:=0;iso2:=0;faith:=0;es:=0;rs:=0;weak:=0;wmark:=0;
 for i in ids do
  if Runtime()-st>limit then Print("CPU cap\n");break;fi;
  P:=SmallGroup(n,i);v:=v+1;
  if v mod 400=0 then Print("Progress ",v-1," groups, ",ct," eligible, ",Runtime()-st," ms\n");fi;
  if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),x->x mod 4=0) then continue;fi;
  phi:=NaturalHomomorphismByNormalSubgroup(P,FrattiniSubgroup(P));A:=Image(phi);pc:=Pcgs(A);d:=Length(pc);
  forms:=Filtered(Tuples([0,1]*Z(2),d),a->not IsZero(a));
  groups:=[];
  for f in forms do
   b:=NullspaceMat(TransposedMat([f]));
   Add(groups,PreImage(phi,Subgroup(A,List(b,u->Product([1..d],h->pc[h]^IntFFE(u[h]))))));
  od;
  ab:=List(groups,AbelianInvariants);Ms:=fail;
  for j in [1..Length(forms)] do
   for k in [j+1..Length(forms)] do
    if ab[j]<>ab[k] then continue;fi;
    l:=Position(forms,forms[j]+forms[k]);if l<=k or ab[l]<>ab[k] then continue;fi;
    G:=groups{[j,k,l]};N:=Intersection(G[1],G[2]);
    if IsAbelian(N) or Centralizer(P,N)<>Centre(N) then continue;fi;
    if Ms=fail then Ms:=EvKernelsToC4(P);fi;
    L:=Filtered(Ms,M->not ForAny(G,Y->IsSubset(Y,M)));
    if IsEmpty(L) then continue;fi;
    hit:=Length(Set(G,RtSig))=1;
    if hit then
     sig:=RtSig(N);weak:=weak+Number(L,M->RtSig(M)=sig);
    fi;
    wmark:=wmark+Length(L);
    e:=IdGroup(N);sg:=Number(L,M->IdGroup(M)=e);
    if sg=0 then continue;fi;
    ct:=ct+sg;
    if Length(Set(G,IdGroup))<3 then iso2:=iso2+sg;fi;
    if Faithful(N,G) then faith:=faith+sg;fi;
    if Length(Set(G,EvInv))=1 then es:=es+sg;fi;
    if hit then rs:=rs+sg;fi;
   od;
  od;
 od;
 Print("Order ",n," groups ",v," exact eligible ",ct," faithful ",faith," iso2 ",iso2," EvInv equal ",es," RtSig equal ",rs," weak eligible ",wmark," simultaneous signature hits ",weak," ms ",Runtime()-st,"\n");
end;;
if IsBound(WorkerRef) then
 idsRef:=List(SplitString(StringFile("cosci/c2/test1/pair256.txt"),",\n\r"),Int);;
 Pairs(256,idsRef{Filtered([1..Length(idsRef)],i->i mod 3=WorkerRef)},170000);
else
 Pairs(128,[1..NrSmallGroups(128)],135000);
fi;

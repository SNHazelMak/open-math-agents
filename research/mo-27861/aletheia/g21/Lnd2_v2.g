Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lnd2_vlib.g");
# (a) the printed pc presentation
F:=FreeGroup(7); g:=GeneratorsOfGroup(F);
rels:=[g[1]^2/g[5]]; for i in [2..7] do Add(rels,g[i]^2); od;
spec:=rec();
cm:=function(j,i)
  if [j,i]=[2,1] then return g[5]; fi; if [j,i]=[3,1] then return g[6]; fi;
  if [j,i]=[4,1] then return g[5]*g[6]; fi; if [j,i]=[3,2] then return g[7]; fi;
  if [j,i]=[4,2] then return g[5]; fi; return One(F); end;
for i in [1..7] do for j in [i+1..7] do Add(rels,Comm(g[j],g[i])/cm(j,i)); od; od;
G:=F/rels; Print("printed presentation: size=",Size(G)," id=",IdGroup(G),"\n");
# (b) explicit x,y on SmallGroup(16,3)
N:=SmallGroup(16,3); f:=Pcgs(N);
Print("pc rels 16,3: f1^2=",f[1]^2," f2^2=",f[2]^2," f3^2=",f[3]^2," [f2,f1]=",Comm(f[2],f[1])," [f3,f1]=",Comm(f[3],f[1])," [f3,f2]=",Comm(f[3],f[2]),"\n");
Print("centre=",Centre(N)," derived=",DerivedSubgroup(N),"\n");
x:=GroupHomomorphismByImages(N,N,AsList(f),[f[1]*f[3],f[2]*f[4],f[3],f[4]]);
y:=GroupHomomorphismByImages(N,N,AsList(f),[f[1]*f[3]*f[4],f[2],f[3],f[4]]);
Print("x,y homs: ",x<>fail," ",y<>fail,"\n");
if x=fail or y=fail then QUIT_GAP(0); fi;
Print("bijective ",IsBijective(x)," ",IsBijective(y)," orders ",Order(x)," ",Order(y)," commute ",x*y=y*x,"\n");
V:=Group(x,y); innset:=Set(List(AsList(N),n->ConjugatorAutomorphism(N,n)));
Print("|V|=",Size(V)," fixZ=",ForAll(AsList(V),a->ForAll(AsList(Centre(N)),z->Image(a,z)=z)),
  " admissibleFull=",VAdmissible(N,V,innset),"\n");
# (c) all six ordered bases of D8/Z, and also Q8
for qi in [3,4] do
 Q:=SmallGroup(8,qi); hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q)); VQ:=Image(hq);
 nz:=Filtered(AsList(VQ),v->v<>One(VQ));
 for b1 in nz do for b2 in nz do if b1<>b2 then
   av:=GroupHomomorphismByImages(VQ,V,[b1,b2],[x,y]); act:=CompositionMapping(av,hq);
   P0:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P0); P:=Image(iso); K:=Image(Embedding(P0,2)*iso);
   pre:=List([b1,b2],b->PreImagesRepresentative(hq,b));
   Print("Q=",[8,qi]," basis reps orders=",List(pre,Order)," id=",IdGroup(P)," |R|=",VRel(P,K),"\n");
 fi; od; od;
od;
QUIT_GAP(0);

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g21/Lnd2_vlib.g");
N:=SmallGroup(16,3); f:=Pcgs(N);
x:=GroupHomomorphismByImages(N,N,AsList(f),[f[1]*f[3],f[2]*f[4],f[3],f[4]]);
y:=GroupHomomorphismByImages(N,N,AsList(f),[f[1]*f[3]*f[4],f[2],f[3],f[4]]);
Q:=SmallGroup(8,3); hq:=NaturalHomomorphismByNormalSubgroup(Q,Centre(Q));
refl:=Filtered(AsList(Q),q->Order(q)=2 and not q in Centre(Q));
r:=refl[1]; s:=First(refl,t->not t*r in Centre(Q) and t<>r);
VQ:=Image(hq); V:=Group(x,y);
av:=GroupHomomorphismByImages(VQ,V,[Image(hq,r),Image(hq,s)],[x,y]); act:=CompositionMapping(av,hq);
P0:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(P0); P:=Image(iso);
K:=Image(Embedding(P0,2)*iso); S:=Image(Embedding(P0,1)*iso);
pi:=NaturalHomomorphismByNormalSubgroup(P,K);
qiso:=IsomorphismGroups(Image(pi),Q);  # any identification is fine for T up to iso over Q-twist
Print("seed id=",IdGroup(P),"\n");
# T_Q(P) directly from the definition, GAP right-action convention
AP:=AutomorphismGroup(P);
els:=AsSSortedList(P); pa:=ActionHomomorphism(AP,els,function(e,a) return Image(a,e); end); APp:=Image(pa); if Size(APp)<>Size(AP) then Error("unfaithful"); fi;
D:=DirectProduct(Q,APp); e1:=Embedding(D,1); e2:=Embedding(D,2);
piQ:=pi*qiso;
# R(P) as subgroup of AP: brute filter on generators of stabilizer
Rgens:=[]; 
csets:=List(GeneratorsOfGroup(P),g->Set(AsList(RightCoset(K,g)),z->PositionSorted(els,z)));
RPp:=Stabilizer(APp,csets,OnTuplesSets);
RP:=Group(List(GeneratorsOfGroup(RPp),p->PreImagesRepresentative(pa,p)));
if not ForAll(GeneratorsOfGroup(RP),a->ForAll(GeneratorsOfGroup(P),g->g^-1*Image(a,g) in K)) then Error("R check"); fi;
Print("|R(P)| = ",Size(RP),"\n");
Tgens:=Concatenation(List(GeneratorsOfGroup(RP),a->Image(e2,Image(pa,a))),
   List(GeneratorsOfGroup(P),g->Image(e1,Image(piQ,g))*Image(e2,Image(pa,ConjugatorAutomorphism(P,g)))));
T:=Subgroup(D,Tgens);
Print("|T|=",Size(T),"\n");
# verify every generator satisfies the defining condition pi*beta = c_q * pi (GAP convention: q -> conj by q)
pr1:=Projection(D,1); pr2:=Projection(D,2);
ok:=ForAll(GeneratorsOfGroup(T),t->ForAll(GeneratorsOfGroup(P),g->
   Image(piQ,Image(PreImagesRepresentative(pa,Image(pr2,t)),g)) = Image(piQ,g)^Image(pr1,t)));
Print("T generators satisfy definition: ",ok,"\n");
KT:=Intersection(T,Image(e2));
Print("|ker piT|=",Size(KT)," = |R(P)|? ",Size(KT)=Size(RP),"\n");
ti:=IsomorphismPcGroup(T); Tp:=Image(ti); KTp:=Image(ti,KT);
Print("T class=",NilpotencyClassOfGroup(Tp)," T/KT id=",IdGroup(Tp/KTp)," rank=",RankPGroup(Tp),"\n");
rr:=VRel(Tp,KTp);
Print("R(T) order=",rr," factors=",Collected(Factors(rr))," equals claim: ",rr=350490707179057918771200,"\n");
QUIT_GAP(0);


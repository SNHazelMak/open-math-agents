SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start:=Runtime();;
if not IsBound(capms) then capms:=420000; fi;
if not IsBound(orders) then orders:=[16,32,64,128,256]; fi;
Fr:=FrattiniSubgroup;;
UU:=Y->ClosureGroup(Fr(Fr(Y)),CommutatorSubgroup(Fr(Y),Y));;
R:=function(Y) local F; F:=DerivedSubgroup(Y);
  return ClosureGroup(Fr(F),CommutatorSubgroup(F,Y)); end;;
Om:=Y->Omega(Y,2,1);;
lg:=n->LogInt(n,2);;
fails:=[];; counts:=rec();;
Inc:=function(nm) if not IsBound(counts.(nm)) then counts.(nm):=0; fi;
  counts.(nm):=counts.(nm)+1; end;;
Chk:=function(nm,cond,info)
  Inc(nm);
  if not cond then Add(fails,[nm,info]); Print("FAIL ",nm," ",info,"\n"); fi;
end;;
NList:=function(P)
 local phi,E,pc,d,res,S,mat,ns,gens;
 phi:=NaturalHomomorphismByNormalSubgroup(P,Fr(P)); E:=Image(phi); pc:=Pcgs(E); d:=Length(pc);
 res:=[];
 if d<2 then return res; fi;
 for S in Subspaces(GF(2)^d,2) do
   mat:=TransposedMat(BasisVectors(Basis(S)));
   ns:=NullspaceMat(mat);
   gens:=List(ns,v->PreImagesRepresentative(phi,PcElementByExponents(pc,List(v,IntFFE))));
   Add(res,ClosureGroup(Fr(P),gens));
 od;
 return res;
end;;
MList:=function(P)
 local Q0,hom,Q,ig,ords,res,a,i0,c4,z,h;
 Q0:=ClosureGroup(DerivedSubgroup(P),Agemo(P,2,2));
 hom:=NaturalHomomorphismByNormalSubgroup(P,Q0); Q:=Image(hom);
 if IsTrivial(Q) then return []; fi;
 ig:=IndependentGeneratorsOfAbelianGroup(Q); ords:=List(ig,Order);
 if not 4 in ords then return []; fi;
 c4:=CyclicGroup(IsPcGroup,4); z:=First(Elements(c4),x->Order(x)=4);
 res:=[];
 for a in Cartesian(List(ords,o->[0..o-1]*(4/o))) do
   i0:=PositionProperty(a,x->x mod 2=1);
   if i0=fail or a[i0]=3 then continue; fi;
   h:=GroupHomomorphismByImages(Q,c4,ig,List(a,x->z^x));
   Add(res,PreImage(hom,Kernel(h)));
 od;
 return res;
end;;
WMat:=function(N,B,g)
 local phi,Wg,pc,bs;
 phi:=NaturalHomomorphismByNormalSubgroup(N,B); Wg:=Image(phi); pc:=Pcgs(Wg);
 bs:=List(pc,w->PreImagesRepresentative(phi,w));
 return List(bs,w->List(ExponentsOfPcElement(pc,Image(phi,w^g*w^-1)),x->x*Z(2)));
end;;
TestCfg:=function(P,M,N,tag)
 local D,A,B,L,H,F,X,Z0,t,W,reps,Gs,gv,v,EB,Is,S,tauM,tauD,XZ,K,C,img,mats,rks,dW,s,r,dimS,
       hom,kerS,Sv,info,g,n,u;
 Inc("configs");
 info:=[tag];
 D:=Intersection(M,N); A:=Fr(M); B:=Fr(N); L:=Fr(P); H:=DerivedSubgroup(M);
 F:=DerivedSubgroup(N); X:=DerivedSubgroup(P); Z0:=Fr(D);
 t:=First(GeneratorsOfGroup(N),a->not a^2 in M);
 Chk("setup",t<>fail and Size(A)=Size(B) and Index(P,D)=16 and IsSubgroup(A,X)=IsSubgroup(A,X),info);
 Chk("T2.LBge2",t^2 in B and not t^2 in A and Index(L,B)>=2,info);
 reps:=Filtered(List(RightTransversal(M,D),x->x),x->not x in D);
 Gs:=List(reps,x->ClosureGroup(N,x));
 Chk("setup3",Length(Set(Gs))=3,info);
 W:=UU(M);
 if Index(L,B)=2 then
   Inc("T2.eqcase");
   Chk("T2.struct",A=Intersection(L,D) and L=ClosureGroup(A,t^2) and IsSubgroup(A,X),info);
   Chk("T2.LP",IsSubgroup(W,CommutatorSubgroup(L,P)) and UU(P)=ClosureGroup(W,t^4),info);
   if t^4 in W then
     Chk("T2.descentU",UU(N)=W and ForAll(Gs,g->UU(g)=W),info);
   else
     Chk("T2.descentOmega",Om(L)=Om(A) and Om(B)=Om(A) and ForAll(Gs,g->Om(Fr(g))=Om(A)),info);
   fi;
 fi;
 gv:=List(reps,u->First(RightCoset(N,u),g->g^2=One(P)));
 K:=R(N);
 for v in [1..3] do
   if gv[v]<>fail then
     g:=gv[v]; Inc("L3.oneline");
     img:=List(GeneratorsOfGroup(N),n->Comm(n,g));
     Chk("L3.Iv",ClosureGroup(B,img)=Fr(Gs[v]) and IsSubgroup(ClosureGroup(D,B),ClosureGroup(B,img))
         and 2*lg(Index(ClosureGroup(B,img),B))<=lg(Index(N,B)),info);
     C:=DerivedSubgroup(Gs[v]);
     Chk("L6.(1)",C=ClosureGroup(F,img) and IsSubgroup(R(Gs[v]),K) and IsSubgroup(F,R(Gs[v]))
         and R(Gs[v])=ClosureGroup(K,Concatenation(GeneratorsOfGroup(CommutatorSubgroup(C,N)),List(img,c->c^2)))
         and ForAll(img,c->Comm(c,g)=c^-2),info);
   fi;
 od;
 if not fail in gv then
   Inc("exterior3");
   EB:=ClosureGroup(D,B);
   Is:=List(gv,g->ClosureGroup(B,List(GeneratorsOfGroup(N),n->Comm(n,g))));
   S:=ClosureGroup(B,Concatenation(List(gv,g->List(GeneratorsOfGroup(D),d->Comm(d,g)))));
   Chk("L3.hyper",Index(N,EB)=2 and ClosureGroup(Is)=L,info);
   Chk("L3.S",S=ClosureGroup(H,B) and S=ClosureGroup(A,B) and S=ClosureGroup(B,CommutatorSubgroup(D,M)) and S<>B,info);
   tauM:=ClosureGroup(A,List(GeneratorsOfGroup(M),m->Comm(m,t)));
   tauD:=ClosureGroup(A,List(GeneratorsOfGroup(D),m->Comm(m,t)));
   XZ:=ClosureGroup(X,Z0);
   Chk("P3a.formulas",Index(L,B)=2*Index(tauM,A) and Index(S,B)=2*Index(tauD,A),info);
   Chk("P3a.images",tauM=ClosureGroup(X,A) and tauD=ClosureGroup(F,A),info);
   Chk("P3a.inter",t^4 in XZ and t^4 in ClosureGroup(A,F) and IsSubgroup(XZ,A) and Intersection(L,D)=XZ
       and XZ=ClosureGroup(X,A) and Intersection(ClosureGroup(A,B),D)=ClosureGroup(A,F),info);
   if Intersection(B,D)=F then
     Inc("L6.BD=F");
     Chk("L6.ids",IsSubgroup(ClosureGroup(H,F),A) and ClosureGroup(X,B)=L
         and ForAll([1..3],v->ClosureGroup(DerivedSubgroup(Gs[v]),B)=Fr(Gs[v])),info);
   fi;
   rks:=List(Is,I->lg(Index(I,B))); dW:=lg(Index(N,B)); s:=lg(Index(L,B)); dimS:=lg(Index(S,B));
   if Length(Set(rks))=1 and rks[1]>0 and s>=2 then
     Inc("L4.hyp");
     Chk("L4.dimW",dW>=4,info);
     if dW=4 then
       Inc("L4.dim4");
       mats:=List(gv,g->WMat(N,B,g));
       if s=2 then
         Chk("L4.plane",S=L and ForAll(gv,g->IsSubgroup(B,CommutatorSubgroup(S,Group(g)))) and
           ((rks[1]=1 and Length(Set(List(mats,m->NullspaceMat(m))))>=1 and
              Intersection(List(mats,m->VectorSpace(GF(2),NullspaceMat(m),Zero(GF(2)^4))))=VectorSpace(GF(2),NullspaceMat(mats[1]),Zero(GF(2)^4))
              and VectorSpace(GF(2),NullspaceMat(mats[1]),Zero(GF(2)^4))=VectorSpace(GF(2),NullspaceMat(mats[2]),Zero(GF(2)^4)))
            or (rks[1]=2 and ForAll(Is,I->I=S))),info);
       else
         Chk("L4.regular",s=3 and rks[1]=2 and dimS=1,info);
       fi;
     fi;
   fi;
 fi;
end;;
ids:=0;; capped:=false;;
for o in orders do
  nid:=0;
  for i in [1..NumberSmallGroups(o)] do
    if Runtime()-start>capms then capped:=true; break; fi;
    P:=SmallGroup(o,i); nid:=nid+1; ids:=ids+1;
    if IsAbelian(P) or RankPGroup(P)<3 then continue; fi;
    Ms:=MList(P); if Ms=[] then continue; fi;
    Ns:=NList(P); idN:=List(Ns,IdGroup);
    for M in Ms do
      KM:=ClosureGroup(M,Fr(P)); idM:=IdGroup(M);
      for j in [1..Length(Ns)] do
        if IsSubgroup(KM,Ns[j]) or idN[j]<>idM then continue; fi;
        TestCfg(P,M,Ns[j],[o,i,j]);
      od;
    od;
  od;
  Print("order ",o," IDs visited ",nid," of ",NumberSmallGroups(o)," cumulative counts ",counts,"\n");
  if capped then break; fi;
od;
Print("total IDs visited ",ids," capped ",capped," failures ",Length(fails),"\n");
Print("CPU ms ",Runtime()-start," lemma_screen complete\n");
QUIT_GAP(0);




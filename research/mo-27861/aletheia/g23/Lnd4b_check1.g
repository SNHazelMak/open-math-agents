Read("../screenlib.g");;
ScreenSelfTest();
Read("../g19/U2_lib.g");;
SizeScreen([220,100]);;

LBHyper:=function(X)
  local s;
  s:=UpperCentralSeriesOfGroup(X);
  return First(s,u->ForAll(s,v->Size(v)<=Size(u)));
end;;

# GAP uses right actions; (q,a) represents (q,a^-1) in the proof.
LBEdge:=function(tag,P,N,D,fixed)
  local pi,Q,H,L,M,dat,ap,Y,e,f,g,d,a,r,T,pr,K,B,J,W,C,U,df,lf,ab,
        Z,nn,cc,v,beta;
  pi:=NaturalHomomorphismByNormalSubgroup(P,N);
  Q:=Image(pi); H:=Intersection(N,LBHyper(P)); L:=Last(LowerCentralSeriesOfGroup(P));
  M:=Size(N)/Size(H);
  dat:=U2Data(P,pi,Q,AutomorphismGroup(Q));
  ap:=IsomorphismPermGroup(AutomorphismGroup(P));
  Y:=DirectProduct(Q,Image(ap)); e:=Embedding(Y,1); f:=Embedding(Y,2);
  g:=GeneratorsOfGroup(P);
  d:=GroupHomomorphismByImages(P,Y,g,List(g,x->
     Image(e,Image(pi,x))*Image(f,Image(ap,InnerAutomorphism(P,x)))));
  r:=Image(f,Image(ap,dat.R)); T:=ClosureGroup(Image(d),r);
  pr:=RestrictedMapping(Projection(Y,1),T);
  K:=Kernel(pr); B:=Intersection(K,LBHyper(T)); J:=Last(LowerCentralSeriesOfGroup(T));
  W:=PreImage(d,Intersection(B,Image(d)));
  if Kernel(d)<>Intersection(N,Centre(P)) or not ForAll(g,x->Image(pr,Image(d,x))=Image(pi,x))
     or K<>r or Size(T)<>Size(Q)*Size(dat.R) or not IsSubgroup(H,W)
     then Print(tag," diag ",[Size(Kernel(d)),Size(Intersection(N,Centre(P))),K=r,
       Size(K),Size(r),Size(T),Size(Q)*Size(dat.R),Size(H),Size(W),IsSubgroup(H,W)],"\n");
     Error("diagonal or inverse hypercentre"); fi;
  C:=ClosureGroup(B,Image(d,N));
  df:=Index(H,W); lf:=Index(K,C);
  if Size(K)/Size(B)<>M*df*lf then Error("defect formula"); fi;
  if df*lf=1 then
    if Image(d,L)<>J or Size(J)*Size(Intersection(L,Kernel(d)))<>Size(L)
       then Error("residual transport"); fi;
    U:=Filtered(AsList(dat.R),a->ForAll(g,x->Image(a,x)*x^-1 in H));
    if Size(U)<>Size(B) or not ForAll(U,a->Image(f,Image(ap,a)) in B)
       then Error("relative kernel"); fi;
  fi;
  if fixed then
    if Size(Intersection(H,D))<>1 or Size(H)*Size(D)<>Size(P)
       or not IsSubgroup(Centralizer(P,H),D) or Size(Intersection(H,L))<>1
       then Error("source product"); fi;
    if Size(Intersection(Image(d,D),B))<>1 or Size(Image(d,D))*Size(B)<>Size(T)
       or not IsSubgroup(Centralizer(T,B),Image(d,D)) or IsomorphismGroups(H,B)=fail
       then Error("target product isomorphism"); fi;
    nn:=Intersection(D,N); Z:=Centre(nn);
    if Size(Intersection(Centre(D),nn))<>1 or Size(Centralizer(Z,D))<>1
       or Size(Centre(N))<>Size(Z)*Size(Centre(H))
       then Error("centre splitting"); fi;
    cc:=NaturalHomomorphismByNormalSubgroup(D,nn);
    v:=Image(cc); beta:=U2Data(D,cc,v,AutomorphismGroup(v));
    if Size(beta.R)<>Size(nn) then Error("rigidity"); fi;
  fi;
  ab:=AbelianInvariants(Q);
  Print(tag,"  Qab=",ab,"  ",[Size(P),Size(Q),Size(N),Size(H),M,Size(K),Size(B),Size(K)/Size(B),
        df,lf,Size(L),Size(J),Size(Intersection(N,Centre(P))),Size(Centre(N))],"  fixedCheck=",fixed,"\n");
end;;

LBProd:=function(tag,D,M,H,fixed)
  local Y,e,f,N;
  Y:=DirectProduct(D,H); e:=Embedding(Y,1); f:=Embedding(Y,2);
  N:=ClosureGroup(Image(e,M),Image(f));
  LBEdge(tag,Y,N,Image(e),fixed);
end;;

LBSuite:=function()
  local A,S,V,D,F,X,R,K,u,w,G,j,h;
  Print("[P,Q,N,H,M,N+,H+,M+,def1,def2,L,L+,C,Z(N)] (orders)\n");
  A:=AlternatingGroup(5); S:=SymmetricGroup(4);
  V:=Group((1,2)(3,4),(1,3)(2,4));
  LBEdge("S4 -> S3",S,V,S,true);
  LBProd("S4*C2 -> S3",S,V,Group((1,2)),true);
  LBProd("S3*Q8 -> S3",SymmetricGroup(3),Group(()),Image(IsomorphismPermGroup(QuaternionGroup(8))),false);
  LBProd("A4*C3 -> A4",AlternatingGroup(4),Group(()),Group((1,2,3)),false);
  LBProd("A5*C3 -> A5",A,Group(()),Group((1,2,3)),false);
  LBProd("A5*D8 -> A5",A,Group(()),Group((1,2,3,4),(1,3)),true);
  LBProd("A5*Q8 -> A5",A,Group(()),Image(IsomorphismPermGroup(QuaternionGroup(8))),false);
  X:=Image(IsomorphismPermGroup(SL(2,5)));
  LBEdge("SL(2,5) -> A5",X,Centre(X),fail,false);
  LBProd("SL(2,5)*C2 -> SL(2,5)",X,Group(()),Group((1,2)),false);
  G:=Image(IsomorphismPermGroup(GL(2,3)));
  K:=DerivedSubgroup(DerivedSubgroup(G));
  if SafeId(K)<>[8,4] then Error("Q8"); fi;
  LBEdge("GL(2,3) -> S3",G,K,fail,false);
  F:=Group(List([2..5],j->(1,2)*(2*j-1,2*j)));
  u:=(1,3,5,7,9)(2,4,6,8,10); w:=(1,3,5)(2,4,6);
  D:=ClosureGroup(Group(u,w),F);
  if not IsPerfectGroup(D) or Size(D)<>960 or not IsNormal(D,F) then Error("deleted module"); fi;
  LBEdge("2^4:A5 -> A5",D,F,D,true);
  LBProd("(2^4:A5)*D8 -> A5",D,F,Group((1,2,3,4),(1,3)),true);
end;;
LBSuite();
Print("Lnd4b CHECK1 PASS\n");
QUIT_GAP(0);

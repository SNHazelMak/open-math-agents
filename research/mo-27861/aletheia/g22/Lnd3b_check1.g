Read("../screenlib.g");;
ScreenSelfTest();
Read("../g19/U2_lib.g");;
SizeScreen([195,100]);;

# GAP uses right actions. A pair (q,a) below corresponds to (q,a^-1)
# in the left-composition convention of the proof.
LBTest:=function(P,pi,p,tag)
  local Q,N,d,C,V,DAT,Inn,A,iso,D,e1,e2,T,rho,gens,a,img,q,delta,
        shifters,lifts,relgens,i,v,f,L,E,H,de,B,seen,tab,m,mp,bound,U,
        g,K,good;
  Q:=Image(pi); N:=Kernel(pi); C:=Intersection(N,Centre(P));
  V:=Subgroup(C,Filtered(AsList(C),x->x^p=One(C)));
  gens:=MinimalGeneratingSet(Q); d:=Length(gens);
  DAT:=U2Data(P,pi,Q,AutomorphismGroup(Q));
  Inn:=U2Inn(Q,Range(DAT.rho)); A:=PreImage(DAT.rho,Inn);
  iso:=IsomorphismPermGroup(A);
  D:=DirectProduct(Q,Image(iso)); e1:=Embedding(D,1); e2:=Embedding(D,2);
  L:=[];
  for a in GeneratorsOfGroup(A) do
    img:=Image(DAT.rho,a);
    q:=First(AsList(Q),x->InnerAutomorphism(Q,x)=img);
    Add(L,Image(e1,q)*Image(e2,Image(iso,a)));
  od;
  Append(L,List(GeneratorsOfGroup(Centre(Q)),x->Image(e1,x)));
  T:=Subgroup(D,L); rho:=RestrictedMapping(Projection(D,1),T);
  if Size(T)<>Size(Q)*Size(DAT.R) then Error("T size"); fi;
  g:=GeneratorsOfGroup(P);
  delta:=GroupHomomorphismByImages(P,T,g,List(g,x->
     Image(e1,Image(pi,x))*Image(e2,Image(iso,InnerAutomorphism(P,x)))));
  if delta=fail or Kernel(delta)<>C or not ForAll(g,x->Image(rho,Image(delta,x))=Image(pi,x))
     then Error("Delta"); fi;
  lifts:=List(gens,x->PreImagesRepresentative(pi,x));
  relgens:=Concatenation(lifts,GeneratorsOfGroup(N));
  shifters:=[];
  for i in [1..d] do
    for v in MinimalGeneratingSet(V) do
      img:=ShallowCopy(relgens); img[i]:=img[i]*v;
      f:=GroupHomomorphismByImages(P,P,relgens,img);
      if f=fail or not IsBijective(f) or not f in DAT.R then Error("shear"); fi;
      Add(shifters,Image(e2,Image(iso,f)));
    od;
  od;
  U:=Subgroup(T,shifters);
  if Size(U)<>Size(V)^d or not IsSubgroup(Centralizer(T,Image(delta)),U)
     then Error("shear size or commutation"); fi;
  good:=function(X,r,E)
    return IsAbelian(E) and p mod Exponent(E)=0 and Size(Image(r,Centralizer(X,E)))=Size(Q);
  end;
  seen:=0; tab:=[]; m:=1;
  for E in AllSubgroups(N) do
    if not good(P,pi,E) then continue; fi;
    seen:=seen+1; m:=Maximum(m,Size(E)); H:=Centralizer(P,E);
    de:=Image(delta,E); B:=ClosureGroup(de,U);
    if Size(Intersection(de,U))<>1 or not IsSubgroup(Kernel(rho),B)
       or not good(T,rho,B) or not IsSubgroup(Centralizer(T,B),Image(delta,H))
       or Size(B)*Size(Intersection(E,V))<>Size(E)*Size(V)^d
       or Size(B)<Size(E)*Size(V)^(d-1) then Error("propagation"); fi;
    Add(tab,[Size(E),Size(de),Size(B)]);
  od;
  bound:=m*Size(V)^(d-1); mp:="skip";
  K:=Kernel(rho);
  if Size(K)<=96 then
    mp:=Maximum(List(Filtered(AllSubgroups(K),E->good(T,rho,E)),Size));
    if mp<bound then Error("maximal orders"); fi;
  fi;
  Print(tag," ",[SafeId(Q),NilpotencyClassOfGroup(Q),Size(P),Size(N),d,Size(V),
         Size(K),seen,m,bound,mp]," ",Collected(tab),"\n");
  return [T,Kernel(rho)];
end;;

LBFailure:=function()
  local Q,r,b,N,w,u,v,act,Y,iso,P,S,X,R,B,x,pi,wrong,f,succ,K;
  Q:=DihedralGroup(IsPcGroup,16);
  r:=First(AsList(Q),a->Order(a)=8);
  b:=First(AsList(Q),a->Order(a)=2 and not a in Group(r));
  N:=ElementaryAbelianGroup(8); w:=MinimalGeneratingSet(N);
  u:=GroupHomomorphismByImages(N,N,w,[w[1]*w[2],w[2]*w[3],w[3]]);
  v:=GroupHomomorphismByImages(N,N,w,[w[1]*w[2],w[2],w[3]]);
  act:=GroupHomomorphismByImages(Q,Group(u,v),[r,b],[u,v]);
  if act=fail or Kernel(act)<>Centre(Q) or Size(Image(act))<>8 then Error("action"); fi;
  Y:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(Y); P:=Image(iso);
  S:=Embedding(Y,1)*iso; X:=List(w,a->Image(Embedding(Y,2)*iso,a));
  R:=Image(S,r); B:=Image(S,b); x:=X[1]; wrong:=R*B*R^-1;
  if x^B<>x*X[2] or x^wrong<>x*X[2]*X[3] or x^B=x^wrong then Error("failure witness"); fi;
  f:=GroupHomomorphismByImages(P,P,Concatenation(X,[R,B]),Concatenation(X,[R,wrong]));
  if f<>fail then Error("psi_r should fail"); fi;
  Print("D16 action image 8, central kernel 2; x^b=xy but x^(rbr^-1)=xyz; psi_r fails\n");
  pi:=GroupHomomorphismByImages(P,Q,Concatenation(X,[R,B]),
                               Concatenation(List(X,a->One(Q)),[r,b]));
  succ:=LBTest(P,pi,2,"failed-psi");
  iso:=IsomorphismPcGroup(succ[1]); P:=Image(iso); K:=Image(iso,succ[2]);
  LBTest(P,NaturalHomomorphismByNormalSubgroup(P,K),2,"failed-psi-next");
end;;

LBSuite:=function()
  local Q,P,N,p,k,i,g,ng,a,act,Y,iso,pi,ns,num;
  Print("[Qid,classQ,|P|,|N|,d,|V|,|R|,admissibleE,m,bound,mPlus] counts [|E|,|DeltaE|,|Eplus|]\n");
  LBFailure();
  P:=DihedralGroup(IsPcGroup,32);
  LBTest(P,NaturalHomomorphismByNormalSubgroup(P,Centre(P)),2,"nonsplit");
  Q:=DihedralGroup(IsPcGroup,16);
  for N in [DihedralGroup(IsPcGroup,8),ElementaryAbelianGroup(4)] do
    P:=DirectProduct(Q,N); LBTest(P,Projection(P,1),2,"direct");
  od;
  num:=0;
  for k in [16,32,81] do
    p:=FactorsInt(k)[1];
    for i in [1..NrSmallGroups(k)] do
      Q:=SmallGroup(k,i);
      if NilpotencyClassOfGroup(Q)<3 then continue; fi;
      g:=MinimalGeneratingSet(Q); N:=CyclicGroup(p^2); ng:=MinimalGeneratingSet(N);
      a:=GroupHomomorphismByImages(N,N,ng,[ng[1]^(1+p)]);
      act:=GroupHomomorphismByImages(Q,Group(a),g,
               Concatenation([a],List([2..Length(g)],j->IdentityMapping(N))));
      if act=fail then Error("cyclic action"); fi;
      Y:=SemidirectProduct(Q,act,N); iso:=IsomorphismPcGroup(Y); P:=Image(iso);
      ns:=Image(Embedding(Y,2)*iso);
      pi:=NaturalHomomorphismByNormalSubgroup(P,ns);
      LBTest(P,pi,p,"cyclic-twist");
      num:=num+1;
    od;
  od;
  Print("cyclic twists: ",num,"\n");
end;;
LBSuite();
Print("Lnd3b CHECK1 PASS\n");
QUIT_GAP(0);

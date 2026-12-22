# Verifier (review_1) test of draft_1 Lemmas 1-7 on every moved-family configuration
# (D, t, alpha, b, d), up to Aut(D)-conjugacy, with |D| in ORDERS (ambient order 16|D|).
SizeScreen([4000,24]);; LoadPackage("smallgrp");; LoadPackage("io");;
VStart := IO_gettimeofday().tv_sec;;
VClock := function() return IO_gettimeofday().tv_sec - VStart; end;;
NFail := 0;;
Stats := rec(cfg:=0, faithW:=0, nonfaith:=0, mn:=0, l3:=0, l4inv:=0, l4el:=0, l5:=0, l5chain:=0, l6:=0, l7:=0);;
VBad := function(s) NFail:=NFail+1; Print("FAIL ",s,"\n"); end;;

VBuild := function(D,a,b,t,d)
  local o,Z,V,H,zH,bH,tH,A,h,S,s,y,z,p,q,rel,sub,iso,nat,f,P;
  A:=Group([a,b,t,IdentityMapping(D)]);
  o:=Order(d); Z:=CyclicGroup(IsPermGroup,4*o); V:=AlternatingGroup(4); H:=DirectProduct(Z,V);
  zH:=Image(Embedding(H,1),MinimalGeneratingSet(Z)[1]);
  bH:=Image(Embedding(H,2),(1,2)(3,4)); tH:=Image(Embedding(H,2),(1,2,3));
  h:=GroupHomomorphismByImages(H,A,[zH,bH,tH],[a,b,t]);
  if h=fail then return fail; fi;
  S:=SemidirectProduct(H,h,D); s:=Embedding(S,1); y:=Embedding(S,2);
  z:=Image(s,zH); p:=Image(s,bH); q:=Image(s,bH^tH);
  if not ForAll(GeneratorsOfGroup(D),x->Image(y,x)^z=Image(y,Image(a,x))) then return fail; fi;
  rel:=z^4*Image(y,d)^-1; sub:=ClosureGroup(Image(y),[z,p,q]);
  iso:=IsomorphismPcGroup(sub);
  nat:=NaturalHomomorphismByNormalSubgroup(Image(iso),Subgroup(Image(iso),[Image(iso,rel)]));
  f:=x->Image(nat,Image(iso,x));
  P:=Image(nat);
  return rec(P:=P, base:=f(Image(y)), z:=f(z), p:=f(p), q:=f(q), phi:=x->f(Image(y,x)));
end;;

VDer := function(D,g,maps)
  return ClosureGroup(DerivedSubgroup(D),Concatenation(List(maps,f->List(g,x->x^-1*Image(f,x)))));
end;;

VAbK := function(H,k) return Product(AbelianInvariants(H),v->Minimum(v,k)); end;;

VTest := function(D,a,b,t,d)
  local B,P,base,N,M,c,g,phi,Gs,ids,nd,md,hom,fW,Fr,fh,Q,pc,vec,mat,I,X,Tm,T,X2T,dbar,
        k,s,frm,isoMN,tnF0,r,Mab,Nab,ph,H,e,x,y,m,pw,sub,j,invN;
  Stats.cfg:=Stats.cfg+1;
  g:=MinimalGeneratingSet(D); c:=b^t; e:=AsList(D);
  B:=VBuild(D,a,b,t,d);
  if B=fail then VBad(["build",IdGroup(D)]); return; fi;
  P:=B.P; base:=B.base; phi:=B.phi;
  N:=ClosureGroup(base,B.z); M:=ClosureGroup(base,[B.p*B.z^2,B.q]);
  # Lemma 1
  if Size(P)<>16*Size(D) or Intersection(M,N)<>base or not IsNormal(P,M) or not IsNormal(P,N)
     or AbelianInvariants(P/M)<>[4] or AbelianInvariants(P/N)<>[2,2] then VBad(["L1 marking",IdGroup(D)]); return; fi;
  Gs:=List([B.p,B.q,B.p*B.q],x->ClosureGroup(N,x));
  if Size(Gs[1])<>512 then
    ids:=List(Gs,IdGroup);
    if Length(Set(ids))<>1 then VBad(["L1 Gi",IdGroup(D),ids]); fi;
  fi;
  # Lemma 2 derived formulas
  nd:=VDer(D,g,[a]); md:=VDer(D,g,[b*a^2,c]);
  if DerivedSubgroup(N)<>ClosureGroup(TrivialSubgroup(P),List(GeneratorsOfGroup(nd),phi)) then VBad(["L2 N'",IdGroup(D)]); fi;
  if DerivedSubgroup(M)<>ClosureGroup(TrivialSubgroup(P),List(GeneratorsOfGroup(md),phi)) then VBad(["L2 M'",IdGroup(D)]); fi;
  hom:=NaturalHomomorphismByNormalSubgroup(D,nd);
  fW:=f->ForAll(g,x->Image(hom,Image(f,x))=Image(hom,x));
  if fW(b) then
    Stats.nonfaith:=Stats.nonfaith+1;
    if fW(t) and not IsSubset(DerivedSubgroup(N),DerivedSubgroup(P)) then VBad(["L2 P'<=N'",IdGroup(D)]); fi;
  else
    Stats.faithW:=Stats.faithW+1;
    if not IsSubset(base,Centre(M)) then VBad(["L2 Z(M)<=D",IdGroup(D)]); fi;
  fi;
  isoMN := IdGroup(M)=IdGroup(N);
  if isoMN then Stats.mn:=Stats.mn+1;
    Print("MN ",IdGroup(D)," M=",IdGroup(M)," |M'|=",Size(DerivedSubgroup(M))," |d|=",Order(d)," faithW=",not fW(b),"\n"); fi;
  # Lemma 3
  if IsAbelian(D) and isoMN then Stats.l3:=Stats.l3+1;
    if Size(DerivedSubgroup(M))>8 then VBad(["L3",IdGroup(D)]); fi; fi;
  # Lemma 4
  Fr:=FrattiniSubgroup(D); r:=RankPGroup(D);
  tnF0 := not ForAll(g,x->x^-1*Image(t,x) in Fr);
  if not fW(t) and not tnF0 then VBad(["L4 Burnside",IdGroup(D)]); fi;
  invN := ForAny(Difference(AsList(N),AsList(base)),x->Order(x)=2);
  if invN and r>0 then
    Stats.l4inv:=Stats.l4inv+1;
    fh:=NaturalHomomorphismByNormalSubgroup(D,Fr); Q:=Image(fh); pc:=Pcgs(Q);
    vec:=x->ExponentsOfPcElement(pc,Image(fh,x))*Z(2);
    mat:=f->List(pc,u->vec(Image(f,PreImagesRepresentative(fh,u))));
    I:=IdentityMat(r,GF(2)); X:=mat(a)-I; Tm:=mat(t)-I;
    T:=NullspaceMat(Tm);
    if T=[] then X2T:=[]; else X2T:=T*X^2; fi;
    dbar:=vec(d);
    if not IsZero(dbar) then
      if X2T=[] then VBad(["L4 norm",IdGroup(D)]);
      elif RankMat(Concatenation(X2T,[dbar]))>RankMat(X2T) then VBad(["L4 norm",IdGroup(D)]); fi;
    fi;
  fi;
  if DerivedSubgroup(D)=Fr and d in DerivedSubgroup(D) then
    Stats.l4el:=Stats.l4el+1;
    if Exponent(M/DerivedSubgroup(M))>2 then VBad(["L4 elem",IdGroup(D)]); fi;
  fi;
  # Lemma 5
  if r<=3 then Stats.l5:=Stats.l5+1;
    if isoMN and tnF0 then VBad(["L5 iso",IdGroup(D)]); fi;
    if tnF0 and not ForAll(g,x->x^-1*Image(a,x) in Fr) then VBad(["L5 alpha",IdGroup(D)]); fi;
    if tnF0 and invN and RankPGroup(M)=RankPGroup(N) and Exponent(M/DerivedSubgroup(M))>=4 then
      Stats.l5chain:=Stats.l5chain+1;
      if VAbK(M,4)=VAbK(N,4) then VBad(["L5 chain",IdGroup(D)]); fi;
    fi;
  fi;
  # Lemma 7
  for k in [2,4,8,16,32] do
    for H in [[N,nd,4],[M,md,2]] do
      s:=H[3];
      frm:=Minimum(k,s)^(4/s)*Size(D)/Size(ClosureGroup(H[2],Concatenation(List(e,x->x^k),[d^Maximum(1,k/s)]))); 
      if frm<>VAbK(H[1],k) then VBad(["L7 ab",IdGroup(D),k,s]); fi;
    od;
  od;
  for y in [[B.z,4,[a]],[B.p*B.z^2,2,[b*a^2]],[B.q,2,[c]]] do
    for j in [1..Minimum(8,Size(D))] do
      x:=Random(e); m:=y[2];
      pw:=y[1]^m*Product(List([m-1,m-2..0],i->phi(Image(y[3][1]^i,x))));
      if (y[1]*phi(x))^m<>pw or Order(y[1]*phi(x))<>m*Order(pw) then VBad(["L7 order",IdGroup(D)]); fi;
    od;
  od;
  Stats.l7:=Stats.l7+1;
end;;

VEnumerate := function(n,id,cap)
  local D,A,e,ix,g,per,unper,Ap,tc,t,T,ac,al,C,L,adm,tr,fromtr,orbs,b,ds,d,pa,pb,pt,inner;
  D:=SmallGroup(n,id); e:=AsList(D); ix:=x->Position(e,x); g:=MinimalGeneratingSet(D);
  A:=AutomorphismGroup(D);
  if Size(A)>cap then Print("CAPSKIP ",n," ",id," ",Size(A),"\n"); return; fi;
  per:=u->PermList(List(e,x->ix(Image(u,x))));
  unper:=p->GroupHomomorphismByImages(D,D,g,List(g,x->e[ix(x)^p]));
  Ap:=Group(List(GeneratorsOfGroup(A),per),());
  inner:=x->PermList(List(e,y->ix(y^x)));
  for tc in ConjugacyClasses(Ap) do
    t:=Representative(tc); if not Order(t) in [1,3] then continue; fi;
    T:=Centralizer(Ap,t);
    for ac in ConjugacyClasses(T) do
      al:=Representative(ac);
      ds:=Filtered(e,x->ix(x)^al=ix(x) and ix(x)^t=ix(x) and inner(x)=al^4);
      if ds=[] then continue; fi;
      if not IsAbelian(D) and n mod Order(al)<>0 then VBad(["L6 order",n,id]); fi;
      C:=Centralizer(Ap,al); L:=Centralizer(C,t);
      adm:=Filtered(AsList(C),b->b^2=() and b*b^t=b^(t^2));
      fromtr:=Set(Filtered(List(RightTransversal(C,L),x->x^-1*x^t),b->b^2=() and b*b^t=b^(t^2)));
      Stats.l6:=Stats.l6+1;
      if Set(adm)<>fromtr then VBad(["L6 transversal",n,id]); fi;
      orbs:=OrbitsDomain(L,adm,OnPoints);
      for b in List(orbs,o->o[1]) do
        for d in ds do
          if ix(d)^b<>ix(d) then continue; fi;
          VTest(D,unper(al),unper(b),unper(t),d);
        od;
      od;
    od;
  od;
end;;

for n in ORDERS do
  for id in [1..NrSmallGroups(n)] do
    if VClock()>TLIM then Print("TIMELIMIT at ",n," ",id,"\n"); break; fi;
    if IsBound(FILT) and not FILT(SmallGroup(n,id)) then continue; fi;
    VEnumerate(n,id,CAP);
  od;
  Print("ORDER ",n," done ",VClock()," ",Stats," fails ",NFail,"\n");
od;
Print("VDONE ",Stats," fails ",NFail,"\n");
QUIT;

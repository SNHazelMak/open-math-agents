# Verifier (review_2): independent tests of draft_2 Lemmas 1-5b on every moved-family configuration
# (D,t,alpha,b,d) up to Aut(D)-conjugacy for |D| in ORDERS (ambient order 16|D|).
SizeScreen([4000,24]);; LoadPackage("smallgrp");; LoadPackage("io");;
VStart := IO_gettimeofday().tv_sec;;
VClock := function() return IO_gettimeofday().tv_sec - VStart; end;;
NFail := 0;;
V2S := rec(cfg:=0, faith:=0, nonfaith:=0, l1:=0, l3F:=0, l4inv:=0, l4el:=0, l5:=0, l5a:=0, l5b:=0, l5b_p0:=0, l5b_pn:=0, mn:=0);;
V2Bad := function(s) NFail:=NFail+1; Print("FAIL ",s,"\n"); end;;
V2Ind := function(f,hom) local Q; Q:=Image(hom);
  return GroupHomomorphismByImages(Q,Q,GeneratorsOfGroup(Q),List(GeneratorsOfGroup(Q),x->Image(hom,Image(f,PreImagesRepresentative(hom,x))))); end;;
V2Build := function(D,a,b,t,d)
  local o,Z,V,H,zH,bH,tH,A,h,SS,s,y,z,p,q,rel,sub,iso,nat,f,P;
  A:=Group([a,b,t,IdentityMapping(D)]);
  o:=Order(d); Z:=CyclicGroup(IsPermGroup,4*o); V:=AlternatingGroup(4); H:=DirectProduct(Z,V);
  zH:=Image(Embedding(H,1),MinimalGeneratingSet(Z)[1]);
  bH:=Image(Embedding(H,2),(1,2)(3,4)); tH:=Image(Embedding(H,2),(1,2,3));
  h:=GroupHomomorphismByImages(H,A,[zH,bH,tH],[a,b,t]);
  if h=fail then return fail; fi;
  SS:=SemidirectProduct(H,h,D); s:=Embedding(SS,1); y:=Embedding(SS,2);
  z:=Image(s,zH); p:=Image(s,bH); q:=Image(s,bH^tH);
  rel:=z^4*Image(y,d)^-1; sub:=ClosureGroup(Image(y),[z,p,q]);
  iso:=IsomorphismPcGroup(sub);
  nat:=NaturalHomomorphismByNormalSubgroup(Image(iso),Subgroup(Image(iso),[Image(iso,rel)]));
  f:=x->Image(nat,Image(iso,x));
  P:=Image(nat);
  return rec(P:=P, base:=f(Image(y)), z:=f(z), p:=f(p), q:=f(q), phi:=x->f(Image(y,x)));
end;;
V2Der := function(D,g,maps) return NormalClosure(D,ClosureGroup(DerivedSubgroup(D),Concatenation(List(maps,f->List(g,x->x^-1*Image(f,x)))))); end;;
RRv := function(X) local U; U:=DerivedSubgroup(X); return ClosureGroup(CommutatorSubgroup(U,X),Agemo(U,2)); end;;
EEv := function(X) local f; f:=NaturalHomomorphismByNormalSubgroup(X,DerivedSubgroup(X)); return PreImage(f,Omega(Image(f),2,1)); end;;
LLv := function(X) local U; U:=DerivedSubgroup(EEv(X)); return ClosureGroup(CommutatorSubgroup(U,X),Agemo(U,2)); end;;
V2NGe4 := X->Number(AbelianInvariants(X),i->i>=4);
V2Test := function(D,a,b,t,d)
  local B,P,base,N,M,c,g,phi,Gs,nd,md,homW,fW,faith,V2Fr,r,invN,fh,Q,pc,vec,mat,I,X,T,X2T,dbar,H,Yel,
        h4,Bq,aB,tB,fixB,F,ok,K0,isoMN,mdY;
  V2S.cfg:=V2S.cfg+1; g:=GeneratorsOfGroup(D); c:=b^t;
  B:=V2Build(D,a,b,t,d); if B=fail then V2Bad(["build",IdGroup(D)]); return; fi;
  P:=B.P; base:=B.base; phi:=B.phi;
  N:=ClosureGroup(base,B.z); M:=ClosureGroup(base,[B.p*B.z^2,B.q]);
  if Size(P)<>16*Size(D) or Intersection(M,N)<>base or not IsNormal(P,M) or not IsNormal(P,N)
     or AbelianInvariants(P/M)<>[4] or AbelianInvariants(P/N)<>[2,2] then V2Bad(["L1 marking",IdGroup(D)]); return; fi;
  Gs:=List([B.p,B.q,B.p*B.q],x->ClosureGroup(N,x));
  if Size(Gs[1])<=256 then V2S.l1:=V2S.l1+1; if Length(Set(List(Gs,IdGroup)))<>1 then V2Bad(["L1 Gi",IdGroup(D)]); fi; fi;
  nd:=V2Der(D,g,[a]); md:=V2Der(D,g,[b*a^2,c]);
  if DerivedSubgroup(N)<>Group(List(GeneratorsOfGroup(nd),phi),One(P)) then V2Bad(["L2 N'",IdGroup(D)]); fi;
  if DerivedSubgroup(M)<>Group(List(GeneratorsOfGroup(md),phi),One(P)) then V2Bad(["L2 M'",IdGroup(D)]); fi;
  homW:=NaturalHomomorphismByNormalSubgroup(D,nd);
  fW:=f->ForAll(g,x->Image(homW,Image(f,x))=Image(homW,x));
  faith := not fW(b);
  isoMN := false;
  if Size(M)<=256 then isoMN:=IdGroup(M)=IdGroup(N); elif AbelianInvariants(M)=AbelianInvariants(N) and Size(DerivedSubgroup(M))=Size(DerivedSubgroup(N)) then isoMN:=IsomorphismGroups(M,N)<>fail; fi;
  if isoMN then V2S.mn:=V2S.mn+1; Print("MN ",IdGroup(D)," faith=",faith," |M'|=",Size(DerivedSubgroup(M)),"\n"); fi;
  if not faith then V2S.nonfaith:=V2S.nonfaith+1;
    if not IsSubset(DerivedSubgroup(N),DerivedSubgroup(P)) then V2Bad(["L2 P'<=N'",IdGroup(D)]); fi;
  else V2S.faith:=V2S.faith+1;
    if Size(D)/Size(nd)<8 then V2Bad(["L2 |W|>=8",IdGroup(D)]); fi;
    if Size(D)/Size(nd)=8 and not IsElementaryAbelian(D/nd) then V2Bad(["L2 W=C2^3",IdGroup(D)]); fi;
    if not IsSubset(base,Centre(M)) then V2Bad(["L2 Z(M)<=D",IdGroup(D)]); fi;
    if fW(t) then V2Bad(["L2 t faithful",IdGroup(D)]); fi;
  fi;
  # Lemma 3: abelian D, faithful: every abelian normal F with M/F=C4 has DF=M and M' elementary of order <=4
  if IsAbelian(D) and faith then
    for F in Filtered(NormalSubgroups(M),F->Size(F)=Size(D) and IsAbelian(F) and AbelianInvariants(M/F)=[4]) do
      V2S.l3F:=V2S.l3F+1;
      if ClosureGroup(base,F)<>M or not (IsElementaryAbelian(DerivedSubgroup(M)) or IsTrivial(DerivedSubgroup(M))) or Size(DerivedSubgroup(M))>4 then V2Bad(["L3",IdGroup(D)]); fi;
    od;
  fi;
  # Lemma 4
  V2Fr:=FrattiniSubgroup(D); r:=RankPGroup(D); H:=DerivedSubgroup(D); Yel:=(H=V2Fr);
  if ForAll(g,x->x^-1*Image(t,x) in V2Fr) and not ForAll(g,x->x^-1*Image(t,x) in H) then V2Bad(["L4 Burnside",IdGroup(D)]); fi;
  invN := ForAny(AsList(base),x->Order(B.z^2*x)=2);
  fh:=NaturalHomomorphismByNormalSubgroup(D,V2Fr); Q:=Image(fh); pc:=Pcgs(Q);
  vec:=x->ExponentsOfPcElement(pc,Image(fh,x))*Z(2);
  mat:=f->List(pc,u->vec(Image(f,PreImagesRepresentative(fh,u))));
  I:=IdentityMat(r,GF(2)); X:=mat(a)-I; T:=NullspaceMat(mat(t)-I);
  dbar:=vec(d);
  if invN then V2S.l4inv:=V2S.l4inv+1;
    if not IsZero(dbar) then
      if T=[] then V2Bad(["L4 norm",IdGroup(D)]);
      else X2T:=T*X^2; if RankMat(Concatenation(X2T,[dbar]))>RankMat(X2T) then V2Bad(["L4 norm",IdGroup(D)]); fi; fi;
    fi;
  fi;
  if Yel and d in H then V2S.l4el:=V2S.l4el+1; if Exponent(M/DerivedSubgroup(M))>2 then V2Bad(["L4 elem",IdGroup(D)]); fi; fi;
  # Lemma 5: r<=3, faithful, involution over z^2 D => M^ab not iso N^ab
  if r<=3 and faith and invN then V2S.l5:=V2S.l5+1;
    if AbelianInvariants(M)=AbelianInvariants(N) then V2Bad(["L5",IdGroup(D)]); fi; fi;
  # Lemma 5a: alpha^2=1 on B=Y/4Y, t-fixed summand of B exponent<=2, invN => parity of #invariants>=4 differs
  h4:=NaturalHomomorphismByNormalSubgroup(D,ClosureGroup(H,Agemo(D,2,2)));
  Bq:=Image(h4); aB:=V2Ind(a,h4); tB:=V2Ind(t,h4);
  fixB:=Group(List(AsList(Bq),x->x*Image(tB,x)*Image(tB^2,x)),One(Bq));
  if invN and ForAll(GeneratorsOfGroup(Bq),x->Image(aB^2,x)=x) and Exponent(fixB)<=2 then V2S.l5a:=V2S.l5a+1;
    if (V2NGe4(M)-V2NGe4(N)) mod 2 = 0 then V2Bad(["L5a",IdGroup(D)]); fi; fi;
  # Lemma 5b: Y=C2^5, faithful, invN, d notin M'  => R or L separates M,N in the stated direction
  mdY := md;
  if r=5 and Yel and faith and invN and not d in mdY then V2S.l5b:=V2S.l5b+1;
    K0:=ClosureGroup(CommutatorSubgroup(H,D),Agemo(H,2));
    # Step 1 checks: V fixes U=(t-1)Y pointwise mod H; |M'/H|=|N'/H|=4
    if Size(md)/Size(H)<>4 or Size(nd)/Size(H)<>4 then V2Bad(["L5b step1 dims",IdGroup(D)]); fi;
    if not ForAll(g,x->ForAll([b,c],v->(x^-1*Image(t,x))^-1*Image(v,x^-1*Image(t,x)) in H)) then V2Bad(["L5b step1 U fixed",IdGroup(D)]); fi;
    ok := false;
    if Size(RRv(N))>Size(RRv(M)) then ok:=true; V2S.l5b_p0:=V2S.l5b_p0+1; fi;
    if Size(LLv(M))>=4*Size(phi(K0)) and Size(LLv(N))<=2*Size(phi(K0)) then ok:=true; V2S.l5b_pn:=V2S.l5b_pn+1; fi;
    if not ok then V2Bad(["L5b",IdGroup(D),Size(RRv(M)),Size(RRv(N)),Size(LLv(M)),Size(LLv(N)),Size(K0)]); fi;
  fi;
end;;
V2Enum := function(n,id,cap)
  local D,A,e,ix,g,per,unper,Ap,tc,t,T,ac,al,C,L,tr,orbs,b,ds,d,inner,bs;
  D:=SmallGroup(n,id); e:=AsList(D); ix:=x->Position(e,x); g:=MinimalGeneratingSet(D);
  A:=AutomorphismGroup(D);
  if Size(A) mod 3<>0 then return; fi;
  if Size(A)>cap then Print("CAPSKIP ",n," ",id," ",Size(A),"\n"); return; fi;
  per:=u->PermList(List(e,x->ix(Image(u,x))));
  unper:=p->GroupHomomorphismByImages(D,D,g,List(g,x->e[ix(x)^p]));
  Ap:=Group(List(GeneratorsOfGroup(A),per),());
  inner:=x->PermList(List(e,y->ix(y^x)));
  for tc in ConjugacyClasses(Ap) do
    t:=Representative(tc); if Order(t)<>3 then continue; fi;
    T:=Centralizer(Ap,t);
    for ac in ConjugacyClasses(T) do
      al:=Representative(ac);
      if Order(al)>n then continue; fi;
      ds:=Filtered(e,x->ix(x)^al=ix(x) and ix(x)^t=ix(x) and inner(x)=al^4);
      if ds=[] then continue; fi;
      C:=Centralizer(Ap,al); L:=Centralizer(C,t);
      bs:=Set(Filtered(List(RightTransversal(C,L),x->x^-1*x^t),b->b<>() and b^2=() and b*b^t=b^(t^2)));
      orbs:=OrbitsDomain(L,bs,OnPoints);
      for b in List(orbs,o->o[1]) do
        for d in ds do
          if ix(d)^b<>ix(d) then continue; fi;
          V2Test(D,unper(al),unper(b),unper(t),d);
        od;
      od;
    od;
  od;
end;;
for n in ORDERS do
  for id in [1..NrSmallGroups(n)] do
    if VClock()>TLIM then Print("TIMELIMIT at ",n," ",id,"\n"); break; fi;
    if IsBound(FILT) and not FILT(SmallGroup(n,id)) then continue; fi;
    V2Enum(n,id,CAP);
  od;
  Print("ORDER ",n," done ",VClock()," ",V2S," fails ",NFail,"\n");
od;
Print("VDONE ",V2S," fails ",NFail,"\n");
QUIT;


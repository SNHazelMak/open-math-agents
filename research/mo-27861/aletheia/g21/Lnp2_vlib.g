# Verifier library for Lnp2 (independent of the author's scripts).
# Conventions: [a,b]=a*b*a^-1*b^-1 computed literally; automorphisms g applied by Image(g,x).

VRelAut := function(P,N)
  local A,B,h,R;
  A:=AutomorphismGroup(P);
  B:=Stabilizer(A,N,function(V,f) return Image(f,V); end);
  h:=NaturalHomomorphismByNormalSubgroup(P,N);
  R:=Kernel(ActionHomomorphism(B,AsList(Image(h)),
    function(x,f) return Image(h,Image(f,PreImagesRepresentative(h,x))); end));
  return R;
end;

# J normal in N, J<=F, satisfying (1): t in N, [t,F]<=J => t in F.
VCond1 := function(N,F,J)
  local D;
  D:=NaturalHomomorphismByNormalSubgroup(N,J);
  return IsSubgroup(Image(D,F),Centralizer(Image(D),Image(D,F)));
end;

VDisp := function(g,B,natC)
  return Size(Set(AsList(B),b->Image(natC,Image(g,b)*b^-1)));
end;

# Local lemma test.  Returns record of counts; Error on any violation.
# goodJ: list of J satisfying (1); badJ: J<=F normal failing (1) (only recorded).
VLocal := function(P,N,K,goodJ,badJ,maxR)
  local F,C,Kd,R,natC,els,g,h,x,t,act,rN,rJ,J,bt,st,zs;
  F:=Intersection(N,Centralizer(P,K));
  C:=Centre(N);
  Kd:=DerivedSubgroup(K);
  if not IsSubgroup(Centre(P),C) then Error("hyp Z(N)"); fi;
  if not IsSubgroup(Centre(P),Kd) then Error("hyp s(Q')"); fi;
  st:=rec(movers:=0,tests:=0,badstrictfail:=0,badtests:=0,Rsize:=0,sampled:=false);
  if IsList(maxR) then els:=maxR; st.Rsize:=-1; st.sampled:=true;
  else
  R:=VRelAut(P,N); st.Rsize:=Size(R);
  if Size(R)<=maxR then els:=AsList(R);
  else els:=List([1..maxR],i->PseudoRandom(R)); st.sampled:=true; fi;
  fi;
  natC:=NaturalHomomorphismByNormalSubgroup(N,C);
  zs:=GeneratorsOfGroup(Kd);
  for g in els do
    if ForAll(zs,z->Image(g,z)=z) then continue; fi;
    st.movers:=st.movers+1;
    act:=[];
    for h in [g,Inverse(g)] do
      for x in AsList(K) do
        t:=Image(h,x)*x^-1;
        if not t in N then Error("t not in N"); fi;
        if not t in F then AddSet(act,t); fi;
      od;
    od;
    if act=[] then Error("no active t for a mover"); fi;
    rN:=VDisp(g,N,natC);
    if rN<>VDisp(Inverse(g),N,natC) then Error("inverse invariance"); fi;
    for J in goodJ do
      rJ:=VDisp(g,J,natC);
      if rJ>=rN then Error("strictness fails with (1)"); fi;
      for t in act do
        bt:=Size(Set(AsList(J),j->t*j*t^-1*j^-1));
        if bt>rJ then Error("upper bound fails"); fi;
        st.tests:=st.tests+1;
      od;
    od;
    for J in badJ do
      st.badtests:=st.badtests+1;
      if VDisp(g,J,natC)>=rN then st.badstrictfail:=st.badstrictfail+1; fi;
    od;
  od;
  return st;
end;

VJs := function(N,F)
  local good,bad,J;
  good:=[]; bad:=[];
  for J in NormalSubgroups(N) do
    if IsSubgroup(F,J) then
      if VCond1(N,F,J) then Add(good,J); else Add(bad,J); fi;
    fi;
  od;
  return [good,bad];
end;

# Build the successor T (GAP right-action form, isomorphic over Q to the left form
# via (q,f)->(q,f^-1)), its kernel N+, section K+ (q,psi_q) and J+.
VSucc := function(P,N,K)
  local pi,Q,R,A,isoA,Ap,isoQ,Qp,D,e1,e2,y,gensT,T,Np,Kp,Jp,psi,k,fg,kg,iso,Tpc,res;
  pi:=NaturalHomomorphismByNormalSubgroup(P,N);
  Q:=Image(pi);
  R:=VRelAut(P,N);
  A:=Group(Concatenation(GeneratorsOfGroup(R),
        List(GeneratorsOfGroup(P),y->ConjugatorAutomorphism(P,y)),
        [IdentityMapping(P)]));
  # psi_q: fix N pointwise, conjugate K by s(q) (GAP: k -> k^s(q))
  fg:=GeneratorsOfGroup(N); kg:=GeneratorsOfGroup(K);
  psi:=List(kg,q->GroupHomomorphismByImages(P,P,Concatenation(fg,kg),
          Concatenation(fg,List(kg,x->x^q))));
  if fail in psi then Error("psi"); fi;
  A:=ClosureGroup(A,psi);
  isoA:=IsomorphismPermGroup(A); Ap:=Image(isoA);
  isoQ:=IsomorphismPermGroup(Q); Qp:=Image(isoQ);
  D:=DirectProduct(Qp,Ap); e1:=Embedding(D,1); e2:=Embedding(D,2);
  gensT:=Concatenation(
     List(GeneratorsOfGroup(P),y->Image(e1,Image(isoQ,Image(pi,y)))*
                                   Image(e2,Image(isoA,ConjugatorAutomorphism(P,y)))),
     List(GeneratorsOfGroup(R),f->Image(e2,Image(isoA,f))));
  T:=Subgroup(D,gensT);
  Np:=Subgroup(D,List(GeneratorsOfGroup(R),f->Image(e2,Image(isoA,f))));
  Kp:=Subgroup(D,List([1..Length(kg)],i->Image(e1,Image(isoQ,Image(pi,kg[i])))*
                                       Image(e2,Image(isoA,psi[i]))));
  Jp:=Subgroup(D,List(fg,n->Image(e2,Image(isoA,ConjugatorAutomorphism(P,n)))));
  if not IsSubgroup(T,Kp) or not IsSubgroup(Np,Jp) then Error("succ build"); fi;
  if Size(T)<>Size(Q)*Size(R) then Error("succ size"); fi;
  if Size(Kp)<>Size(Q) or Size(Intersection(Kp,Np))<>1 then Error("section"); fi;
  iso:=IsomorphismPcGroup(T); Tpc:=Image(iso);
  res:=rec(T:=Tpc,N:=Image(iso,Np),K:=Image(iso,Kp),J:=Image(iso,Jp),R:=R,
           isoA:=isoA,e2:=e2,iso:=iso);
  return res;
end;

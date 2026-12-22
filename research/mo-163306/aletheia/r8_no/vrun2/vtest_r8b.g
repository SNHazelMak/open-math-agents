SizeScreen([4000,24]);; LoadPackage("smallgrp");;
# Verifier (draft_2) independent tests of the NEW lemmas 20-28 (parts not needing M ~ N).
cnt := rec(); bad := [];
st := Runtime();; CAP:=280000;;
Inc := function(k) if not IsBound(cnt.(k)) then cnt.(k):=0; fi; cnt.(k):=cnt.(k)+1; end;
Chk := function(k,ok,info) Inc(Concatenation(k,"_t")); if not ok then Inc(Concatenation(k,"_FAIL")); if Length(bad)<30 then Add(bad,[k,info]); fi; fi; end;
dd := G -> Length(AbelianInvariants(G/FrattiniSubgroup(G)));
Binom := Binomial;
PowSub := function(G,k) return Subgroup(G, List(AsList(G), g->g^k)); end;
# A,B: group-level collection tests (Lemma 20, Theorem 21)
GroupTests := function(P,id)
  local X,C,e,cl,i,x,y,c,r,lhs,rhs,k,Z,t,g,a,b,a2,ok;
  cl:=NilpotencyClassOfGroup(P); if cl>3 then return; fi;
  X:=DerivedSubgroup(P); C:=CommutatorSubgroup(X,P); Z:=Centre(P);
  for i in [1..12] do
    x:=Random(P); y:=Random(P); c:=Comm(y,x);
    for r in [2,4,8,16] do
      lhs:=(x*y)^r; rhs:=x^r*y^r*c^Binom(r,2)*Comm(c,x)^Binom(r,3)*Comm(c,y)^(Binom(r,2)+2*Binom(r,3));
      Chk("L20_collect",lhs=rhs,[id,r]);
    od;
  od;
  if IsTrivial(X) then return; fi;
  e:=Exponent(X);
  if Exponent(C)>e/2 and not IsTrivial(C) then return; fi;
  k:=e/2;
  for i in [1..12] do
    x:=Random(P); y:=Random(P);
    Chk("L20_e",(x*y)^e = x^e*y^e*Comm(y,x)^(e/2),id);
    Chk("L20_2e",(x*y)^(2*e) = x^(2*e)*y^(2*e),id);
    Chk("L20_sqcomm",Comm(x^2,y)^(e/2)=One(P),id);
    Chk("L20_te",x^e in Z,id);
    if k>=1 then Chk("L20_gt2",(x*y^2)^k*(x^k)^-1 in Z,id); fi;
    Chk("L20_sqnocorr",(x^2*y)^e = x^(2*e)*y^e,id);
  od;
  # S_r subgroups for r=2e
  if Size(P)<=256 then
    a:=Filtered(AsList(P),g->g^(2*e)=One(P));
    Chk("L20_Ssub", Size(Subgroup(P,a))=Length(a), id);
  fi;
  if e>=4 and (IsTrivial(C) or Exponent(C)<=e/4) then
    for i in [1..12] do
      a:=Random(P); a2:=Random(P); b:=Random(P);
      Chk("T21_bimult",Comm(a*a2,b)^k=Comm(a,b)^k*Comm(a2,b)^k and Comm(b,a*a2)^k=Comm(b,a)^k*Comm(b,a2)^k,id);
      Chk("T21_powcomm",Comm(a^k,b)=Comm(a,b)^k,id);
    od;
  fi;
end;
Markings := function(P,cap)
  local Phi,hom,Q,Ns,Ms,res,N,M,Ab,hA,QA,L;
  Phi:=FrattiniSubgroup(P); if Index(P,Phi)<8 then return []; fi;
  hom:=NaturalHomomorphismByNormalSubgroup(P,Phi); Q:=Image(hom);
  Ns:=List(Filtered(NormalSubgroups(Q),S->Index(Q,S)=4),S->PreImage(hom,S));
  L:=ClosureGroup(DerivedSubgroup(P),PowSub(P,4));
  hA:=NaturalHomomorphismByNormalSubgroup(P,L); QA:=Image(hA);
  Ms:=List(Filtered(NormalSubgroups(QA),S->Index(QA,S)=4 and IsCyclic(QA/S)),S->PreImage(hA,S));
  res:=[];
  for N in Ns do for M in Ms do
    if Size(ClosureGroup(M,N))=Size(P) and not IsAbelian(N) and not IsAbelian(M) then Add(res,[M,N]); fi;
    if Length(res)>=cap then return res; fi;
  od; od;
  return res;
end;
MarkTests := function(P,M,N,id)
  local D,F,H,X,J,E,t,x,y,us,v,u,G,LD,HF,g,gs,inv,a,n,trivL,c,Z0,B0,K0,U,S,A,ok,lifts,d,cv,T2,qv,i,Bv;
  D:=Intersection(M,N); F:=DerivedSubgroup(N); H:=DerivedSubgroup(M); X:=DerivedSubgroup(P); J:=Intersection(H,F);
  t:=First(GeneratorsOfGroup(N), g-> not g^2 in D);
  if t=fail then t:=First(AsList(N), g-> not g^2 in D); fi;
  x:=First(GeneratorsOfGroup(M), g-> not g in D);
  y:=First(GeneratorsOfGroup(M), g-> not g in ClosureGroup(D,x));
  us:=[x,y,x*y];
  # Lemma 22 algebra
  LD:=ClosureGroup(F,CommutatorSubgroup(D,M)); HF:=ClosureGroup(H,F);
  Chk("L22_Lstar",IsSubgroup(HF,LD) and Index(HF,LD)<=2,id);
  for u in us do
    Chk("L22_2a",Comm(t,u)^2 in ClosureGroup(F,List(GeneratorsOfGroup(D),d->Comm(d,u))),id);
    Chk("L22_1plusx", ForAll(GeneratorsOfGroup(N),n->Comm(n,u)*Comm(n,u)^u in F),id);
    Chk("L22_Av", DerivedSubgroup(ClosureGroup(N,u)) = ClosureGroup(F,Concatenation(List(GeneratorsOfGroup(D),d->Comm(d,u)),[Comm(t,u)])),id);
  od;
  trivL:=IsSubgroup(F,CommutatorSubgroup(LD,M));
  for v in [1..3] do
    G:=ClosureGroup(N,us[v]);
    inv:=Filtered(AsList(G),g->Order(g)=2 and not g in N);
    for g in inv do
      Chk("L22_even", g in ClosureGroup(M,t^2), id);
      if not g in M then u:=g*t^2; else u:=g; fi;
      Chk("L22_inM", u in M, id);
      if u<>g then Chk("L22_sq", u^2*(t^4*Comm(t,g)^2)^-1 in F, id); fi;
      if trivL then Chk("L22_central", ForAll(GeneratorsOfGroup(P),p->Comm(u^2,p) in F), id); fi;
    od;
  od;
  # Lemma 24/26 conditional: d(H)=d(F)=2, J<=Phi(H), [H,M]<=Phi(H), [F,N]<=Phi(F)
  if dd(H)=2 and dd(F)=2 then
    B0:=FrattiniSubgroup(H); K0:=FrattiniSubgroup(F);
    if IsSubgroup(B0,J) and IsSubgroup(B0,CommutatorSubgroup(H,M)) and IsSubgroup(K0,CommutatorSubgroup(F,N)) then
      Inc("L26_guard");
      Z0:=ClosureGroup(B0,K0); U:=HF;
      Chk("L26_HP",IsSubgroup(B0,CommutatorSubgroup(H,P)),id);
      Chk("L26_UP",IsSubgroup(Z0,CommutatorSubgroup(U,P)) and IsElementaryAbelian(U/Z0),id);
      qv:=[];
      for v in [1..3] do
        G:=ClosureGroup(N,us[v]); A:=DerivedSubgroup(G); S:=FrattiniSubgroup(A);
        inv:=Filtered(AsList(G),g->Order(g)=2 and not g in N);
        cv:=Comm(us[v],t);
        Chk("L26_Abound",IsSubgroup(ClosureGroup(U,cv),A) and IsSubgroup(S,K0),id);
        Chk("L26_Sbound",IsSubgroup(ClosureGroup(Z0,cv^2),S),id);
        if Length(inv)>0 then
          Inc("L26_inv");
          Chk("L26_cv2",ForAll(AsList(D),d->Comm(us[v]*d,t)^2 in ClosureGroup(H,K0)),id);
        fi;
        Add(qv,cv^2);
      od;
      T2:=ClosureGroup(F,B0);
      Chk("L26_qlin",qv[1]*qv[2]*qv[3]^-1 in T2 and ForAll(qv,q->q in U),id);
      # Lemma 25 pieces when T=H/J elementary of order 4 (J=Phi(H)) 
      if J=B0 and Index(H,J)=4 then
        Inc("T25_guard");
        Chk("T25_W",IsSubgroup(Intersection(J,K0),ClosureGroup(FrattiniSubgroup(J),CommutatorSubgroup(J,H))) and IsSubgroup(ClosureGroup(FrattiniSubgroup(J),CommutatorSubgroup(J,H)),DerivedSubgroup(H)),id);
      fi;
    fi;
  fi;
  # Theorem 21 conditional descent identity: class<=3, e>=4, exp C | e/4, lifts with central k-th power
  if NilpotencyClassOfGroup(P)<=3 and not IsTrivial(X) then
    c:=CommutatorSubgroup(X,P); a:=Exponent(X);
    if a>=4 and (IsTrivial(c) or Exponent(c)<=a/4) then
      lifts:=List(us{[1,2]},w->First(AsList(D),d->(w*d)^(a/2) in Centre(P)));
      if not fail in lifts then
        Inc("T21_guard");
        Chk("T21_Hk", PowSub(H,a/2)=PowSub(DerivedSubgroup(D),a/2) and PowSub(X,a/2)=PowSub(F,a/2), id);
      fi;
    fi;
  fi;
end;
for o in [16,32,64,128,256] do
  nr:=NumberSmallGroups(o);
  if o<=64 then ids:=[1..nr]; elif o=128 then ids:=[1..nr]; else ids:=Set(List([1..400],i->Random([1..nr]))); fi;
  for i in ids do
    if Runtime()-st>CAP then break; fi;
    P:=SmallGroup(o,i);
    GroupTests(P,[o,i]);
    if o<=128 or Runtime()-st<CAP-60000 then
      for mk in Markings(P,6) do MarkTests(P,mk[1],mk[2],[o,i]); od;
    fi;
  od;
  Print("order ",o," done at ",Runtime()-st,"ms lastid ",i,"\n",cnt,"\nFAILS ",bad,"\n");
od;
Print(cnt,"\n"); Print("FAILS ",bad,"\n"); Print("vtest_r8b complete\n");
QUIT;


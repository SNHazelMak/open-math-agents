# Verifier test of draft_2 Lemma 1a (class-size bounds from outer actions) and of the
# tails.g implementation, plus Lemma 1 formulas, on every index-4 normal D with
# quotient C2^2 or C4 in SmallGroups of the listed orders. CPU caps via Runtime().
SizeScreen([4000,24]);; LoadPackage("smallgrp");;
Read("tails.g");;
AutC:=rec();;
GetAut:=function(id)
  local key,Ds,A,iso;
  key:=Concatenation("a",String(id[1]),"_",String(id[2]));
  if not IsBound(AutC.(key)) then
    Ds:=SmallGroup(id); A:=AutomorphismGroup(Ds); iso:=IsomorphismPermGroup(A);
    AutC.(key):=rec(D:=Ds,iso:=iso,AP:=Image(iso),
      inn:=List(GeneratorsOfGroup(Ds),a->Image(iso,ConjugatorAutomorphism(Ds,a))),reps:=[]);
  fi;
  return AutC.(key);
end;;
fails:=[];; st:=rec(ids:=0,ext:=0,M:=0,N:=0,classes:=0,compared:=0,sep:=0,tailsimpl:=0);;
Tail:=function(sizes,lim) return List(lim,m->Number(sizes,s->s>=m)); end;;
TestOne:=function(X,D,typ)
  local lim,cls,szX,e,act,lifts,x,y,z,outs,sD,sX,I,L,U,T,r,c,f,Ds,auts,Asub,found,rr,val,ab,PhiD,Fz,B;
  lim:=List([1..LogInt(Size(X),2)],i->2^i);
  cls:=ConjugacyClasses(X);
  szX:=Concatenation(List(cls,c->ListWithIdenticalEntries(Size(c),Size(c))));
  T:=Tail(szX,lim);
  e:=AsList(D); act:=u->PermList(List(e,w->Position(e,w^u)));
  I:=Tail(Concatenation(List(Filtered(cls,c->Representative(c) in D),c->ListWithIdenticalEntries(Size(c),Size(c)))),lim);
  if typ="M" then
    x:=First(GeneratorsOfGroup(X),g->not g in D);
    y:=First(AsList(X),g->not g in ClosureGroup(D,x));
    outs:=Orbits(D,Difference(AsList(X),e),OnPoints);
    sD:=Concatenation(List(outs,o->ListWithIdenticalEntries(Length(o),Length(o))));
    # direct check s_D(r) <= s_X(r) <= 2 s_D(r)
    for r in Difference(AsList(X),e) do
      c:=Size(D)/Size(Centralizer(D,r)); f:=Size(X)/Size(Centralizer(X,r));
      if not f in [c,2*c] then Add(fails,["sM",IdGroup(X)]); fi;
    od;
    L:=I+Tail(sD,lim); U:=I+Tail(2*sD,lim);
    if ForAny([1..Length(lim)],j->L[j]>T[j] or T[j]>U[j]) then Add(fails,["bound",IdGroup(X)]); fi;
    rr:=Tails9(D)((),act(x),act(y));
    if rr[1]<>L or rr[3]<>U then Add(fails,["tails.g M impl",IdGroup(X),rr,L,U]); fi;
    st.tailsimpl:=st.tailsimpl+1;
    lifts:=[x,y]; val:=[L,U]; st.M:=st.M+1;
    # Lemma 1 formula for Phi(M)
    PhiD:=FrattiniSubgroup(D);
    if ClosureGroup(ClosureGroup(PhiD,CommutatorSubgroup(D,X)),[x^2,y^2,Comm(x,y)])<>FrattiniSubgroup(X) then Add(fails,["L1 PhiM",IdGroup(X)]); fi;
  else
    z:=First(AsList(X),g->not g^2 in D);
    rr:=Tails9(D)(act(z),(),());
    if rr[2]<>T then Add(fails,["tails.g N exact",IdGroup(X),rr[2],T]); fi;
    st.tailsimpl:=st.tailsimpl+1;
    lifts:=[z]; val:=T; st.N:=st.N+1;
    PhiD:=FrattiniSubgroup(D);
    Fz:=ClosureGroup(DerivedSubgroup(D),List(GeneratorsOfGroup(D),a->Comm(a,z)));
    if Fz<>DerivedSubgroup(X) then Add(fails,["L1 N'",IdGroup(X)]); fi;
    B:=ClosureGroup(PhiD,Fz);
    if ClosureGroup(B,z^2)<>FrattiniSubgroup(X) then Add(fails,["L1 PhiN",IdGroup(X)]); fi;
    if ClosureGroup(DerivedSubgroup(B),List(GeneratorsOfGroup(B),a->Comm(a,z^2)))<>DerivedSubgroup(FrattiniSubgroup(X)) then Add(fails,["L1 PhiN'",IdGroup(X)]); fi;
  fi;
  # invariance across extensions with the same outer action (Aut(D)-conjugacy of <Inn,lift images>)
  c:=GetAut(IdGroup(D)); Ds:=c.D; f:=IsomorphismGroups(D,Ds);
  auts:=List(lifts,g->Image(c.iso,GroupHomomorphismByImages(Ds,Ds,GeneratorsOfGroup(Ds),
        List(GeneratorsOfGroup(Ds),a->Image(f,PreImagesRepresentative(f,a)^g)))));
  Asub:=Group(Concatenation(c.inn,auts,[One(c.AP)]));
  found:=false;
  for r in c.reps do
    if r[1]=typ and Size(r[2])=Size(Asub) and IsConjugate(c.AP,r[2],Asub) then
      found:=true; st.compared:=st.compared+1;
      if r[3]<>val then Add(fails,["1a invariance",typ,IdGroup(D),r[4],IdGroup(X),r[3],val]); fi;
      break;
    fi;
  od;
  if not found then Add(c.reps,[typ,Asub,val,IdGroup(X)]); st.classes:=st.classes+1; fi;
  st.ext:=st.ext+1;
end;;
Run:=function(n,ids,cap)
  local i,X,D,Q,t0,k;
  t0:=Runtime(); k:=0;
  for i in ids do
    if Runtime()-t0>cap then Print("LIMIT order ",n," at id ",i," visited ",k,"\n"); return; fi;
    X:=SmallGroup(n,i); st.ids:=st.ids+1; k:=k+1;
    for D in NormalSubgroups(X) do
      if Index(X,D)<>4 then continue; fi;
      Q:=AbelianInvariants(X/D);
      if Q=[2,2] then TestOne(X,D,"M"); elif Q=[4] then TestOne(X,D,"N"); fi;
    od;
  od;
  Print("DONE order ",n," visited ",k," ",st," fails ",Length(fails)," cpu ",Runtime()," \n");
end;;

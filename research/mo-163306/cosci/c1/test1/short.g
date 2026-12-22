SizeScreen([4000,24]);;
Read("evolve/evaluate.g");;
H4Short:=function(P,M,N,G,s)
 local H,F,D,U,J,X,t,gs,us,cs,bs,qs,i,j,c,a,b,u,v,h,l,B,T,S,Z,K,L,w,eps,root,rad,gen,rs,alt;
 H:=DerivedSubgroup(M);F:=DerivedSubgroup(N);D:=Intersection(M,N);
 if not (IsSubgroup(Centre(M),H) and IsSubgroup(Centre(N),F) and Exponent(F)<=4 and Exponent(H)<=4) then return;fi;
 s[1]:=s[1]+1;
 gs:=List(G,g->First(Elements(g),x->not x in N and IsOne(x^2)));
 if fail in gs then return;fi;
 s[2]:=s[2]+1;
 J:=Intersection(H,F);U:=ClosureGroup(H,F);X:=DerivedSubgroup(P);
 t:=First(Pcgs(N),x->not x^2 in D);
 eps:=List(gs,g->Position([true,false],g in M)-1);
 us:=List([1..3],i->gs[i]*t^(2*eps[i]));
 cs:=List(us,u->Comm(u,t));bs:=List(cs,c->Comm(c,t));qs:=List(bs,b->b^2);
 rad:=Y->Filtered(Elements(Y),z->ForAll(Pcgs(Y),p->IsOne(Comm(z,p)^2)));
 if ForAll(qs,IsOne) then
  for i in [1..3] do
   K:=G[i];u:=us[i];c:=cs[i];
   if IsOne(c^2) then
    Assert(0,ForAll(Pcgs(K),p->IsOne(Comm(gs[i],p)^2)));
    for a in Pcgs(D) do Assert(0,(u*a)^4=t^8*a^4 and (t^2*a)^4=t^8*a^4);od;
    s[5]:=s[5]+1;
   elif not c^2 in FrattiniSubgroup(F) and ForAll(Pcgs(D),p->IsOne(Comm(t,p)^2)) then
    rs:=Length(rad(D));
    Assert(0,Length(rad(N))=4*rs);
    for L in MaximalSubgroups(K) do
     if NilpotencyClassOfGroup(L)<=2 and not IsSubgroup(FrattiniSubgroup(F),FrattiniSubgroup(DerivedSubgroup(L))) then
      Assert(0,Length(rad(L))<=2*rs);s[6]:=s[6]+1;
     fi;
    od;
   fi;
  od;
 fi;
 Assert(0,Exponent(X)<=4 and Exponent(CommutatorSubgroup(X,P))<=4);
 Assert(0,Product(qs)=One(P));
 if not ForAll(qs,IsOne) then s[3]:=s[3]+1;fi;
 if Exponent(F)=4 then s[4]:=s[4]+1;fi;
 for i in [1..3] do
  u:=us[i];c:=cs[i];b:=bs[i];
  Assert(0,u in M and u^2 in ClosureGroup(U,t^4) and Exponent(CommutatorSubgroup(D,Group(u)))<=2);
  Assert(0,Comm(b,u)=qs[i] and Comm(t^4,u)=qs[i]);
  S:=FrattiniSubgroup(F);K:=DerivedSubgroup(G[i]);L:=FrattiniSubgroup(K);
  Assert(0,L=ClosureGroup(S,c^2));
  Assert(0,CommutatorSubgroup(L,G[i])=Group(qs[i]));
  if not IsOne(qs[i]) then Assert(0,Intersection(L,Centre(G[i]))=S);fi;
  for j in [1..3] do
   v:=us[j];h:=Comm(u,v);
   Assert(0,Comm(b,v)=Comm(bs[j],u));
   Assert(0,h^2=(qs[j]*Comm(b,v))^eps[i]);
   if i<>j then Assert(0,FrattiniSubgroup(H)=ClosureGroup(FrattiniSubgroup(DerivedSubgroup(D)),h^2));fi;
  od;
  if IsOne(qs[i]) then
   Assert(0,NilpotencyClassOfGroup(G[i])<=3 and Exponent(CommutatorSubgroup(K,G[i]))<=2);
  fi;
 od;
 if not ForAll(qs,IsOne) then Assert(0,FrattiniSubgroup(H)=FrattiniSubgroup(DerivedSubgroup(D)));fi;
 if ForAll(qs,IsOne) then Assert(0,Exponent(CommutatorSubgroup(X,P))<=2);fi;
end;;
RunShort4:=function(n,ids)
 local s,i,P,l,M,T,N,t,K;
 s:=[0,0,0,0,0,0];K:=0;
 for i in ids do
  P:=SmallGroup(n,i);
  if not (Length(AbelianInvariants(P))>=3 and Maximum(AbelianInvariants(P))>=4) then continue;fi;
  l:=EvKernelsToC4(P);T:=EvTriples(P);K:=K+1;
  for t in T[2] do
   N:=t[1];
   for M in l do
    if Size(ClosureGroup(M,N))=n then H4Short(P,M,N,T[1]{t[2]},s);fi;
   od;
   if s[1]>=128 then break;fi;
  od;
  if s[1]>=128 or K>=30 then break;fi;
 od;
 Print(n," ",s,"\n");
end;;
for n4 in [16,32,64] do RunShort4(n4,[1..NumberSmallGroups(n4)]);od;
RunShort4(128,Concatenation([696,698,699,1044,1080],[1000..1100]));
RunShort4(256,Concatenation([13875,14226,4689,14044,13632],[10000..10100]));
RunShort4(512,Concatenation([1..250],[10000,25000..205000]));
QUIT;

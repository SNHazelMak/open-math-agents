SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
LowBE:=function(G,r) local l;
  l:=LowerCentralSeriesOfGroup(G);
  return l[Minimum(r,Length(l))];
end;;
EvenBE:=function(G,J) local A,V,K,gens,x;
  gens:=GeneratorsOfGroup(G);
  A:=ClosureGroup(DerivedSubgroup(G),Subgroup(G,List(gens,x->x^4)));
  K:=ClosureGroup(A,Subgroup(J,List(GeneratorsOfGroup(J),x->x^2)));
  V:=ClosureGroup(J,Subgroup(G,Filtered(AsList(G),x->x^2 in A)));
  Assert(0,V=Subgroup(G,Filtered(AsList(G),x->x^2 in K)));
  return V;
end;;
SmallBE:=function(G,s) local ns,D,J,V,c,K,E;
  ns:=NormalSubgroups(G);
  for D in Filtered(ns,d->Index(G,d)=4 and IsCyclic(G/d)) do
    c:=NilpotencyClassOfGroup(G); K:=LowBE(G,c);
    if c>=2 and Exponent(K)=2 then
      E:=Subgroup(G,Filtered(AsList(G),x->x^2 in D));
      Assert(0,LowBE(E,c)=LowBE(D,c));
      s[3]:=s[3]+1;
      if Size(LowBE(D,c))>1 then s[4]:=s[4]+1; fi;
    fi;
    for J in Filtered(ns,j->ForAll(GeneratorsOfGroup(j),x->x^2 in D)) do
      V:=EvenBE(G,J);
      Assert(0,ForAll(AsList(V),x->x^2 in D));
      s[1]:=s[1]+1;
      if Index(G,V)=2 then s[2]:=s[2]+1; fi;
    od;
    break;
  od;
end;;
stBE:=[0,0,0,0];;
for nBE in [16,32] do
  for iBE in [1..NumberSmallGroups(nBE)] do SmallBE(SmallGroup(nBE,iBE),stBE); od;
od;
Print("small [tests, codimension one, top terms, nontrivial old top terms]: ",stBE,"\n");
ControlBE:=function(long)
  local b0,a0,s0,g0,D0,P,T,A,J,D,N,M,B,x,y,t,emb,embD,E,V,K,g,b,ct,phi,Q;
  b0:=List([1..8],i->(2*i-1,2*i));
  a0:=Group(b0);
  s0:=GroupHomomorphismByImages(a0,a0,b0,List([1..8],function(i)
    if i mod 4=0 then return b0[i]; fi;
    return b0[i]*b0[i+1]; end));
  g0:=SemidirectProduct(Group(s0),a0);
  D0:=DihedralGroup(IsPcGroup,32);
  if long then D0:=DirectProduct(D0,CyclicGroup(4)); fi;
  P:=DirectProduct(g0,D0);
  emb:=Embedding(P,1); embD:=Embedding(P,2);
  B:=Image(emb,Image(Embedding(g0,2)));
  t:=Image(emb,Image(Embedding(g0,1),s0));
  T:=CommutatorSubgroup(B,Group(t));
  D:=ClosureGroup(T,Image(embD));
  N:=ClosureGroup(D,Group(t)); M:=ClosureGroup(D,B);
  J:=T;
  K:=LowBE(D,4);
  Assert(0,K=LowBE(M,4) and K=LowBE(N,4) and Size(K)=2);
  x:=Image(emb,Image(Embedding(g0,2),b0[1]));
  y:=Image(emb,Image(Embedding(g0,2),b0[5]));
  ct:=[];
  for b in [x,y,x*y] do
    g:=ClosureGroup(N,Group(b));
    E:=ClosureGroup(D,Group(b,t^2));
    A:=ClosureGroup(DerivedSubgroup(g),Subgroup(g,List(GeneratorsOfGroup(g),u->u^4)));
    phi:=NaturalHomomorphismByNormalSubgroup(g,A); Q:=Image(phi);
    V:=PreImage(phi,Subgroup(Q,Filtered(AsList(Q),u->Order(u)<=2)));
    V:=ClosureGroup(J,V);
    Assert(0,IsSubgroup(E,V) and LowBE(E,4)=K and LowBE(V,4)=K);
    Assert(0,Size(LowBE(g,4))=4);
    Add(ct,[Index(g,V),Size(LowBE(V,4)),Size(LowBE(g,4))]);
  od;
  Print("control long=",long," ",ct,"\n");
end;;
ControlBE(false);
ControlBE(true);
QUIT;

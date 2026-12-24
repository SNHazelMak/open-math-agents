SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
QuotB:=function(q)
  local Q,gens,t,invs,d,G,B,A,E,V,psi,em,s,x,y,r,st;
  Q:=AbelianGroup(IsPcGroup,[2*q,q,2]);
  gens:=IndependentGeneratorsOfAbelianGroup(Q);
  t:=First(gens,x->Order(x)=2*q);
  invs:=Filtered(AsList(Q),x->Order(x)<=2);
  r:=[];
  for d in invs do
    if IsOne(d) then
      G:=DirectProduct(CyclicGroup(2),Q);
    else
      s:=GroupHomomorphismByImages(Q,Q,gens,List(gens,function(x)
        if x=t then return t*d; fi;
        return x; end));
      G:=SemidirectProduct(Group(s),Q);
    fi;
    em:=Embedding(G,2);
    B:=Image(Embedding(G,1));
    A:=ClosureGroup(DerivedSubgroup(G),Subgroup(G,List(GeneratorsOfGroup(G),x->x^(2*q))));
    E:=ClosureGroup(B,Image(em,Subgroup(Q,Filtered(AsList(Q),x->x^q=One(Q)))));
    V:=Subgroup(G,Filtered(AsList(G),x->x^q in A));
    Assert(0,IsSubgroup(V,E) and Index(G,E)=2);
    Assert(0,(V=G)=(d=t^q));
    Add(r,Index(G,V));
  od;
  st:=[0,0];
  for x in invs do for y in invs do
    psi:=List([x,y,x*y],d->r[Position(invs,d)]);
    st[1]:=st[1]+1;
    if Size(Set(psi))=1 then
      st[2]:=st[2]+1; Assert(0,psi=[2,2,2]);
    fi;
  od; od;
  Print("q=",q," profiles [tested,constant] ",st,"\n");
end;;
for qB in [2,4,8] do QuotB(qB); od;
QUIT;

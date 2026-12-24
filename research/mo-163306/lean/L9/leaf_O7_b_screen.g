SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Relative lower exponent-two series, with ambient action Y.
Step7b:=function(A,Y)
  return ClosureGroup(FrattiniSubgroup(A),CommutatorSubgroup(A,Y));
end;;
Depth7b:=function(A,Y,ex)
  local i;
  i:=0;
  while Size(A)>1 do
    if ex then A:=Step7b(A,Y);else A:=CommutatorSubgroup(A,Y);fi;
    i:=i+1;
  od;
  return i;
end;;
Term7b:=function(Y,d,ex)
  local A,i;
  A:=Y;
  for i in [1..d] do
    if ex then A:=Step7b(A,Y);else A:=CommutatorSubgroup(A,Y);fi;
  od;
  return A;
end;;
Words7b:=function(X)
  return [X,FrattiniSubgroup(X),
    ClosureGroup(DerivedSubgroup(X),List(GeneratorsOfGroup(X),g->g^4))];
end;;

# Index-two adjunctions in small groups. Include only actual supplements.
Adj7b:=function(n,cap)
  local start,st,id,P,L,A,W,V,Y,X,B,i,h,d,ex;
  start:=Runtime();st:=[0,0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue;fi;
    W:=Words7b(P);
    for L in MaximalSubgroups(P) do
      V:=Words7b(L);
      for A in NormalSubgroups(P) do
        if IsSubset(L,A) or A=P then continue;fi;
        st[1]:=st[1]+1;
        for i in [1..3] do
          X:=V[i];Y:=W[i];B:=Intersection(A,Y);
          Assert(0,Y=ClosureGroup(X,B));
          for ex in [true,false] do
            d:=Depth7b(B,Y,ex);
            Assert(0,Term7b(Y,d,ex)=Term7b(X,d,ex));
            st[2]:=st[2]+1;
            if Size(Term7b(Y,d,ex))>1 then st[3]:=st[3]+1;fi;
          od;
          if IsAbelian(B) then
            h:=LogInt(Index(B,Centralizer(B,Y)),2);
            Assert(0,d<=h+1);
            st[4]:=st[4]+1;
            if h>0 then st[5]:=st[5]+1;fi;
          fi;
        od;
      od;
      if Runtime()-start>cap then break;fi;
    od;
  od;
  Print("adj ",n," [supplements, tests, nontrivial equal terms, abelian, moving] ",st,"\n");
end;;

# Cyclic index four and the ascending elementary central layers.
Layers7b:=function(n,cap)
  local start,st,id,P,M,A,W,g,r,i,lim,d;
  start:=Runtime();st:=[0,0,0,0,0];
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    P:=SmallGroup(n,id);
    if IsAbelian(P) then continue;fi;
    W:=Words7b(P);
    for M in NormalSubgroups(P) do
      if Index(P,M)<>4 or not IsCyclic(FactorGroup(P,M)) then continue;fi;
      A:=TrivialSubgroup(M);r:=0;
      while A<>M do
        A:=Subgroup(M,Filtered(AsList(M),g->g^2 in A and
          ForAll(GeneratorsOfGroup(M),x->Comm(g,x) in A)));
        r:=r+1;
        if r=1 then
          if Index(A,Centralizer(A,P))>2 then break;fi;
          st[1]:=st[1]+1;
          if Index(A,Centralizer(A,P))=2 then st[2]:=st[2]+1;fi;
        fi;
        lim:=[4*r-2,2*r-1,r];
        for i in [1..3] do
          d:=Depth7b(A,W[i],true);
          Assert(0,d<=lim[i]);
          st[3]:=st[3]+1;
          if r>=2 then st[4]:=st[4]+1;fi;
          if d=lim[i] then st[5]:=st[5]+1;fi;
        od;
      od;
    od;
  od;
  Print("layers ",n," [sections, moving, tests, above first, sharp] ",st,"\n");
end;;

# An admissible functional via its kernel B in Phi(F).
Atom7b:=function(F,B)
  local vals,rad,pair,A,r,cnt,d;
  vals:=AsList(RightTransversal(F,Centre(F)));
  rad:=Filtered(vals,g->ForAll(GeneratorsOfGroup(F),a->Comm(g,a) in B));
  if Length(vals)<>4*Length(rad) or not ForAll(rad,g->g^2 in B) then return false;fi;
  pair:=Filtered(vals,g->ForAll(rad,a->Comm(g,a)=One(F)));
  if Length(pair)<>4 then return false;fi;
  A:=Subgroup(F,List(pair,g->g^2));
  return Size(A)=2 and Number(pair,g->g^2=One(F))=3;
end;;

# Class-two groups with elementary centre; the line adds a disjoint D8 colour.
Aligned7b:=function()
  local n,id,F,G,E,D8,J,C,W,A,X,Z,b,st,old,new,res,r;
  st:=[0,0,0,0];D8:=DihedralGroup(IsPcGroup,8);
  for n in [8,16,32,64] do
    for id in [1..NrSmallGroups(n)] do
      F:=SmallGroup(n,id);
      if IsAbelian(F) or not IsElementaryAbelian(Centre(F)) or
        not IsSubset(Centre(F),FrattiniSubgroup(F)) then continue;fi;
      G:=DirectProduct(F,D8);
      E:=Image(Embedding(G,1));X:=Image(Embedding(G,2));
      C:=Centre(G);
      W:=First(AsList(X),g->Order(g)=2 and not g in C);
      J:=ClosureGroup(ClosureGroup(E,C),W);
      Assert(0,CommutatorSubgroup(DerivedSubgroup(G),G)=
               CommutatorSubgroup(DerivedSubgroup(J),J));
      Assert(0,FrattiniSubgroup(FrattiniSubgroup(J))=
               FrattiniSubgroup(FrattiniSubgroup(G)));
      A:=FrattiniSubgroup(E);Z:=FrattiniSubgroup(G);
      st[1]:=st[1]+1;
      old:=Filtered(MaximalSubgroups(A),b->Atom7b(E,b));
      new:=Filtered(MaximalSubgroups(Z),b->Atom7b(G,b));
      Assert(0,A in new and Length(new)=Length(old)+1);
      Assert(0,ForAll(old,b->ClosureGroup(b,Centre(X)) in new));
      res:=A;
      for b in old do res:=Intersection(res,b);od;
      Assert(0,Intersection(new)=res);
      st[2]:=st[2]+Length(old);st[3]:=st[3]+Length(new);
      if Size(res)=1 then
        st[4]:=st[4]+1;
        Assert(0,Index(E,Centre(E))=4^Length(old));
      fi;
    od;
  od;
  Print("aligned [extensions, old atoms, line atoms, trivial residual] ",st,"\n");
end;;
Markers7b:=function()
  local n,L,F,G,X,E,w,J,H,N,K,B,U,V,Z,h,st;
  st:=[0,0,0];
  for n in [8,16,32,64,128] do
    L:=DihedralGroup(IsPcGroup,n);
    G:=DirectProduct(L,DihedralGroup(IsPcGroup,8));
    E:=Image(Embedding(G,1));X:=Image(Embedding(G,2));
    F:=First(MaximalSubgroups(E),a->not IsCyclic(a));
    w:=First(AsList(X),a->Order(a)=2 and not a in Centre(X));
    K:=ClosureGroup(Centre(X),w);
    J:=ClosureGroup(F,K);H:=ClosureGroup(F,X);N:=ClosureGroup(E,K);
    U:=CommutatorSubgroup(CommutatorSubgroup(H,G),H);
    V:=CommutatorSubgroup(CommutatorSubgroup(J,N),J);
    Assert(0,U=V);
    if Size(U)>1 then st[2]:=st[2]+1;fi;
    U:=FrattiniSubgroup(Intersection(H,FrattiniSubgroup(G)));
    V:=FrattiniSubgroup(Intersection(J,FrattiniSubgroup(N)));
    Assert(0,U=V);
    if Size(U)>1 then st[3]:=st[3]+1;fi;
    st[1]:=st[1]+1;
  od;
  Print("markers [extensions, nontrivial triple, nontrivial powers] ",st,"\n");
end;;
for nn7b in [16,32,64,128] do
  Adj7b(nn7b,6000); Layers7b(nn7b,6000);
od;
Aligned7b();;
Markers7b();;
QUIT;

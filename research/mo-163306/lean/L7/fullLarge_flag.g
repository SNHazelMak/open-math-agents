SizeScreen([4000,24]);;
CheckFlag:=function()
  local B,b,T,g,h1,h2,Q,P,M,D,u,v,z,w,X,Y,S,K,h,i,r,c;
  B:=ElementaryAbelianGroup(IsPcGroup,256);
  b:=IndependentGeneratorsOfAbelianGroup(B);
  T:=Subgroup(B,b{[3..8]});
  g:=GroupHomomorphismByImages(B,B,b,
    [b[1]*b[4],b[2]*b[5],b[3]*b[8],b[4]*b[6],b[5]*b[7],b[6],b[7],b[8]]);
  h1:=GroupHomomorphismByImages(B,B,b,
    [b[1]*b[3],b[2],b[3],b[4]*b[8],b[5],b[6],b[7],b[8]]);
  h2:=GroupHomomorphismByImages(B,B,b,
    [b[1],b[2]*b[3],b[3],b[4],b[5]*b[8],b[6],b[7],b[8]]);
  Q:=Group(g,h1,h2);
  Assert(0,Size(Q)=16 and IsAbelian(Q));
  M:=SemidirectProduct(Q,B);
  v:=Embedding(M,1); u:=Embedding(M,2);
  D:=ClosureGroup(Image(v),Image(u,T));
  X:=UpperCentralSeriesOfGroup(M)[2];
  K:=LowerCentralSeriesOfGroup(M)[3];
  Assert(0,NilpotencyClassOfGroup(M)=3 and NilpotencyClassOfGroup(D)=2);
  Assert(0,Index(M,X)=32 and IsSubgroup(D,X));
  Assert(0,Size(K)=8 and IsElementaryAbelian(DerivedSubgroup(M)));
  Assert(0,Exponent(M)=4 and Intersection(X,Image(u))=Image(u,T));
  S:=ClosureGroup(Image(u),Image(v,Subgroup(Q,[g^2,h1,h2])));
  Assert(0,Index(S,X)=16 and Index(Centre(S),Centre(M))=2);
  Assert(0,IsSubgroup(Centre(M),CommutatorSubgroup(X,S)));
  Print("Local flag [order, class, |K|, upper index, even upper index] ",
     [Size(M),NilpotencyClassOfGroup(M),Size(K),Index(M,X),Index(S,X)],"\n");
end;;
CheckFlag();
CheckIndex:=function()
  local C,c,d,a,b,H,V,F,D,Y,C1,star,s,W,A,T,h,j,counts;
  C:=ElementaryAbelianGroup(IsPcGroup,64);
  c:=IndependentGeneratorsOfAbelianGroup(C);
  counts:=[];
  for j in [6,2] do
    d:=ShallowCopy(c); d[1]:=c[1]*c[3]; d[j]:=c[j]*c[4];
    a:=GroupHomomorphismByImages(C,C,c,d);
    H:=SemidirectProduct(Group(a),C);
    V:=Embedding(H,2); Y:=Image(V);
    C1:=Image(V,Subgroup(C,c{[1..4]}));
    star:=Image(V,c[6]); h:=Image(Embedding(H,1),a);
    F:=ClosureGroup(C1,h); D:=ClosureGroup(F,Image(V,c[5]));
    s:=h*star; T:=Centralizer(Y,s);
    W:=CommutatorSubgroup(Y,Subgroup(H,[s]));
    Assert(0,Size(W)=4 and W=CommutatorSubgroup(H,Subgroup(H,[s])));
    Assert(0,DerivedSubgroup(H)=ClosureGroup(DerivedSubgroup(D),W));
    A:=Index(C1,Intersection(C1,T));
    Assert(0,Index(DerivedSubgroup(H),DerivedSubgroup(D))*A<=4);
    Add(counts,[A,Index(DerivedSubgroup(H),DerivedSubgroup(D))]);
  od;
  Print("Index controls [d, gain] ",counts,"\n");
end;;
CheckIndex();
CheckLength:=function()
  local n,i,G,B,L,F,j,tot,s;
  tot:=[0,0,0];
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if n=64 and i mod 6<>0 then continue; fi;
      G:=SmallGroup(n,i);
      for B in Filtered(NormalSubgroups(G),H->IsAbelian(H) and Size(H)>1) do
        F:=Intersection(B,Centre(G));
        L:=B; s:=0;
        while Size(L)>1 do L:=CommutatorSubgroup(L,G); s:=s+1; od;
        Assert(0,Index(B,F)>=2^(s-1));
        tot[1]:=tot[1]+1;
        if s>=2 then tot[2]:=tot[2]+1; fi;
        if Size(F)=4 and Index(B,F)=2^(s-1) and s>=2 then tot[3]:=tot[3]+1; fi;
      od;
    od;
  od;
  Print("Length [tested, moving, tight with fixed order 4] ",tot,"\n");
end;;
CheckLength();
QUIT;

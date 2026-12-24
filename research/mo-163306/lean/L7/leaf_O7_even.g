SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c4/test1/lib.g");;

Layer7:=function(X,B)
  return Subgroup(X,Filtered(AsList(X),d->d^2 in B and
    ForAll(GeneratorsOfGroup(X),x->Comm(d,x) in B)));
end;;

# The parity hyperplane H may have no extension to a cyclic marking.
# Test the even argument with a general R = U <= B(H); L plays N2.
Even7:=function(n,cap)
  local st,id,H,L,p,U,W,e,t,v,Phi,A,Y,gs,b,M,full,start;
  st:=[0,0,0,0,0,0];start:=Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    H:=SmallGroup(n,id);
    if IsAbelian(H) or Length(AbelianInvariants(H))<2 then continue;fi;
    U:=Soc2(H); e:=Layer7(H,U);
    for p in EvTriples(H)[2] do
      L:=p[1];gs:=Filtered(MaximalSubgroups(H),g->IsSubset(g,L));
      t:=List(gs,g->Layer7(g,U));
      full:=ForAll(t,a->not IsSubset(L,a));
      st[1]:=st[1]+1;
      if Length(Set(t,Size))=1 and ForAny(t,a->not IsSubset(L,a)) then
        st[2]:=st[2]+1;Assert(0,full);
      fi;
      if full then
        st[3]:=st[3]+1;
        Assert(0,Index(e,Intersection(e,L))=4);
        W:=Soc2(L); A:=Layer7(L,W);
        # H=L E(H); hence squares and L-commutators of elements
        # of A, already central on L, also commute with E(H).
        Assert(0,IsSubset(e,A));
        if W<>U then st[4]:=st[4]+1;fi;
        for M in MaximalSubgroups(H) do
          if not IsSubset(M,U) then continue;fi;
          Y:=Layer7(M,Soc2(M));
          Assert(0,Size(Y)>=2*Size(A));
          st[5]:=st[5]+1;
          if Size(Y)=2*Size(A) then st[6]:=st[6]+1;fi;
        od;
      fi;
    od;
  od;
  Print("even ",n," [planes, uniform escaping, all escaping, moving centre, hyperplanes, sharp] ",st,"\n");
end;;

# Test independent characters of breadth-one representatives, and
# the rule that a sum has image spanned by its contributing colours.
Basis7:=function(n,cap)
  local id,st,start,X,Z,P,p,B,a,l,L,V,mask,y,I,j,G;
  st:=[0,0,0,0,0,0];start:=Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime()-start>cap then break;fi;
    X:=SmallGroup(n,id);Z:=Centre(X);
    if IsAbelian(X) or Exponent(Z)<>2 then continue;fi;
    P:=Polar4(X);p:=CD4(P,X);
    if p.m<>Size(X)*Size(Z) then continue;fi;
    B:=[];L:=[];G:=Z;
    for a in RightTransversal(X,Z) do
      if a in G or Index(X,Centralizer(X,a))<>2 then continue;fi;
      Add(B,a);G:=ClosureGroup(G,a);
      Add(L,First(List(GeneratorsOfGroup(X),g->Comm(a,g)),x->x<>One(X)));
    od;
    st[1]:=st[1]+1;
    if Length(B)=0 then continue;fi;
    st[2]:=st[2]+1;
    Assert(0,Index(X,Centralizer(X,G))=2^Length(B));
    if Length(B)>=3 then st[3]:=st[3]+1;fi;
    for mask in Combinations([1..Length(B)]) do
      if Length(mask)=0 then continue;fi;
      y:=Product(B{mask}); I:=Group(L{mask});
      Assert(0,Set(AsList(X),g->Comm(y,g))=Set(AsList(I)));
      st[4]:=st[4]+1;
      if Size(I)=4 then
        st[5]:=st[5]+1;
        if Length(Set(L{mask}))=3 then st[6]:=st[6]+1;fi;
      fi;
    od;
  od;
  Print("basis ",n," [tops, with points, rank>=3, masks, plane, three-colour] ",st,"\n");
end;;

# Artificial rank-three central commutator sections with independent
# characters, including the less frequent dependent triple of colours.
Triple7:=function()
  local a,b,V,W,zero,L,c,d,x,y,r,s,t,B,m,st;
  V:=AsList(GF(2)^3);zero:=Zero(V[1]);st:=0;
  for a in Difference(V,[zero]) do
    for b in Difference(V,[zero,a]) do
      L:=[a,b,a+b];
      for B in Arrangements(Difference(V,[zero]),3) do
        if RankMat(B)<>3 then continue;fi;
        m:=Filtered(V,x->IsZero(Sum([1..3],i->(x*B[i])*L[i])));
        Assert(0,Length(m)=2);
        t:=First(m,x->x<>zero);
        Assert(0,ForAll(B,q->not IsZero(q*t)));
        st:=st+1;
      od;
    od;
  od;
  Print("three-colour restriction ",st,"\n");
end;;

for n7 in [16,32,64,128] do Even7(n7,18000);Basis7(n7,12000);od;
Triple7();
QUIT;

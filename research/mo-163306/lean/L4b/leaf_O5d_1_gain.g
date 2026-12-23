SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# An optimal subgroup contains the centre: adjoining the centre cannot
# reduce the centralizer. Enumerate all such subgroups, not just classes.
O5GainCD := function(X)
  local pi,L,m,Y;
  pi:=NaturalHomomorphismByNormalSubgroup(X,Centre(X));
  L:=List(AllSubgroups(Image(pi)),Y->PreImage(pi,Y));
  m:=Maximum(List(L,Y->Size(Y)*Size(Centralizer(X,Y))));
  L:=Filtered(L,Y->Size(Y)*Size(Centralizer(X,Y))=m);
  return rec(m:=m,L:=L,H:=First(L,Y->ForAll(L,Z->IsSubset(Y,Z))),
             K:=First(L,Y->ForAll(L,Z->IsSubset(Z,Y))));
end;;

O5Gain := function(n,ids)
  local i,M,D,t,u,S,H,K,J,A,gain,G,B,ns,counts;
  counts:=[0,0,0,0,0];
  for i in ids do
    M:=SmallGroup(n,i);
    if IsAbelian(M) then continue; fi;
    ns:=Filtered(NormalSubgroups(M),D->Index(M,D)=4 and not IsCyclic(M/D));
    if IsEmpty(ns) then continue; fi;
    t:=O5GainCD(M); H:=t.H; K:=t.K;
    for D in ns do
      if ClosureGroup(D,H)<>M then continue; fi;
      counts[1]:=counts[1]+1;
      S:=Subgroup(D,Filtered(Elements(Centre(D)),z->z^2=One(D)));
      A:=Intersection(D,H); J:=ClosureGroup(K,S);
      gain:=Index(S,Intersection(S,Centre(M)));
      Assert(0,Intersection(S,K)=Intersection(S,Centre(M)) and gain<=4);
      Assert(0,IsSubset(Centralizer(M,A),J));
      Assert(0,Size(A)*Size(J)*4>=t.m*gain);
      if gain<>4 then continue; fi;
      counts[2]:=counts[2]+1;
      Assert(0,Size(A)*Size(J)=t.m and A in t.L and J in t.L);
      Assert(0,IsSubset(A,S) and IsSubset(Centralizer(M,S),K));
      Assert(0,IsSubset(A,K));
      u:=O5GainCD(D);
      Assert(0,u.m=t.m and A=u.H and J=u.K);
      Assert(0,IsSubset(A,FrattiniSubgroup(H)) and IsSubset(A,CommutatorSubgroup(D,H)));
      if ForAll(t.L,B->B=A or B=H or not IsSubset(B,A)) then
        counts[3]:=counts[3]+1;
      fi;
      for B in Filtered(t.L,B->B<>A and B<>H and IsSubset(B,A)) do
        G:=ClosureGroup(B,D);
        Assert(0,Index(M,G)=2 and IsSubset(D,Centralizer(M,B)));
        Assert(0,Size(B)*Size(Centralizer(G,B))=t.m and not IsSubset(D,B));
        counts[4]:=counts[4]+1;
      od;
      Assert(0,not ForAny(Filtered(MaximalSubgroups(M),G->IsSubset(G,D)),
                G->IsSubset(Centralizer(M,G),S)));
      counts[5]:=counts[5]+1;
    od;
  od;
  Print(n,": ",counts,"\n");
end;;
Print("planes, gain-four, covers, intermediate optima, all lines moving S\n");
for o5Order in [8,16,32] do O5Gain(o5Order,[1..NrSmallGroups(o5Order)]); od;
O5Gain(64,[1,2,3,4,5,11,29,41,52,65,73,80,90,98,111,120,132,155,178,195,207,224,237,242,250,256]);;

# Model the cumulative elementary subgroup and optimal-pair recurrence.
# Direct powers of the order-64 cover control, with N=M and a cyclic
# permutation of the factors. Here N/D is Klein and H_N=M, *not* middle.
O5Shift := function(k)
  local U,t,E,M,D,S,K,f,src,dst,i,F,L,F1,L1,T;
  U:=SmallGroup(64,242);
  t:=O5GainCD(U);
  E:=First(t.L,B->IsElementaryAbelian(B) and Index(U,B)=4);
  Assert(0,E<>fail and t.H=U);
  M:=DirectProduct(List([1..k],i->U));
  src:=List([1..k],i->List(GeneratorsOfGroup(U),x->Image(Embedding(M,i),x)));
  dst:=Concatenation(src{[2..k]},[src[1]]);
  f:=GroupHomomorphismByImages(M,M,Concatenation(src),Concatenation(dst));
  Assert(0,f<>fail and IsBijective(f));
  D:=ClosureGroup(Image(Embedding(M,1),E),Subgroup(M,Concatenation(src{[2..k]})));
  S:=Centre(D); K:=Centre(M); F:=M; L:=TrivialSubgroup(M);
  Assert(0,IsElementaryAbelian(S) and Index(M,D)=4);
  for i in [0..k] do
    T:=ClosureGroup(K,L);
    Assert(0,Centralizer(M,T)=F and Centralizer(M,F)=T);
    Assert(0,Size(F)*Size(T)=Size(M)*Size(K));
    F1:=Intersection(D,Image(f,F)); L1:=ClosureGroup(S,Image(f,L));
    Assert(0,IsSubset(D,L1) and IsSubset(L1,L) and IsElementaryAbelian(L1));
    if i<k then Assert(0,Index(F,F1)=4); else Assert(0,F=F1); fi;
    F:=F1; L:=L1;
  od;
  Print("optimal-pair shift ",k," passed\n");
end;;
for o5Power in [1..3] do O5Shift(o5Power); od;
QUIT;

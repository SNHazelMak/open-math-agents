SizeScreen([4000,24]);;
F4Dir := ".";;
Read("fam4.g");;

CheckCase2 := function(P)
  local cfg,N,M,D,W,g,G,n,c,e,C,Q,h,line,A,E,j,t,L,K,H;
  n:=0; c:=0; e:=0; t:=0;
  for cfg in F4Cases(P) do
    N:=cfg[1]; M:=cfg[2];
    if IdGroup(N)<>IdGroup(M) then continue; fi;
    n:=n+1; D:=Intersection(N,M); W:=DerivedSubgroup(M);
    if W<>DerivedSubgroup(N) then continue; fi;
    c:=c+1;
    h:=NaturalHomomorphismByNormalSubgroup(M,W);
    A:=Image(h); E:=Image(h,D);
    j:=First([1..LogInt(Exponent(A),2)],j->Index(A,ClosureGroup(E,Omega(A,2,j)))=2);
    if j=fail then Error("Lemma 4 violated"); fi;
    h:=NaturalHomomorphismByNormalSubgroup(P,N);
    Q:=Image(h);
    G:=List(Filtered(Elements(Q),g->g<>One(Q)),g->PreImage(h,Subgroup(Q,[g])));
    if IsSubset(Centre(P),D) then
      e:=e+1;
      C:=List(G,H->Number(H,g->g^(2^j)=One(P)));
      if Length(Set(C))<>2 then Error("central D obstruction violated"); fi;
      if j>1 then t:=t+1; fi;
    fi;
  od;
  return [n,c,e,t];
end;;

for ord in [16,32,64] do
  totals:=Sum(List([1..NumberSmallGroups(ord)],i->CheckCase2(SmallGroup(ord,i))));;
  Print("exhaustive order ",ord," [isomorphic, equal-derived, central D, central D j>1] ",totals,"\n");
od;
for ord in [128,256] do
  B:=DirectProduct(SmallGroup(64,56),CyclicGroup(IsPcGroup,ord/64));;
  Print("selected order ",ord," ",CheckCase2(B),"\n");
od;

# Directly verify two claims of Lemmas 1 and 2 in the split model of order 16.
P:=AbelianGroup(IsPcGroup,[4,2,2]);;
g:=IndependentGeneratorsOfAbelianGroup(P);;
t:=First(g,x->Order(x)=4);;
v:=Filtered(g,x->Order(x)=2);;
M:=Subgroup(P,v);; N:=Subgroup(P,[t]);;
alpha:=GroupHomomorphismByImages(P,P,[t,v[1],v[2]],[t,v[2],v[1]*v[2]]);;
G:=List([v[1],v[2],v[1]*v[2]],x->Subgroup(P,[t,x]));;
L:=List(G,H->Intersection(H,M));;
if not IsBijective(alpha) or Image(alpha,N)<>N or Image(alpha,M)<>M or
   List(G,H->Image(alpha,H))<>G{[2,3,1]} or List(L,H->Image(alpha,H))<>L{[2,3,1]} then
  Error("order-16 permutation check");
fi;
Print("Lemmas 1/2 permutation verified on C4 x C2^2\n");
QUIT;

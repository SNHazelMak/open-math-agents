SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# For the split examples X=T:L, with T elementary abelian and L abelian,
# a commuting pair with projections B,E has weight <=
# (|B||C_T(B)|)(|E||C_T(E)|).  Thus when every factor is <= |T|,
# the CD top is the join of TB over all B giving equality.
O2Top:=function(T,L)
 local B,H,r;
 H:=T;
 for B in AllSubgroups(L) do
  r:=Index(T,Centralizer(T,B));
  Assert(0,r>=Size(B));
  if r=Size(B) then H:=ClosureGroup(H,B);fi;
 od;
 return H;
end;;

O2Local:=function(q)
 local k,n,a,col,pairs,p,P,T,t,m,x,M,N,D,L,LM,LN,LD,
       A,H,B,F,C,KM,KN,R,U,W,V,gs,g,J,HG,KG,s;
 # q=2: m,x,t acting on y,w1,w2,u1,u2,z1,z2;
 # q=4: m1,m2,x,t acting on y1,y2,w1,w2,u1,u2,z1,z2.
 if q=2 then k:=3;n:=10;
  pairs:=[[5,1,9],[6,2,9],[4,2,10],[7,3,9],[8,3,10],[4,3,8]];
 else k:=4;n:=12;
  pairs:=[[7,1,11],[8,2,11],[5,3,11],[6,3,12],[9,4,11],[10,4,12],[6,4,10]];
 fi;
 a:=GeneratorsOfGroup(FreeGroup(n+1));
 col:=SingleCollector(a,2);
 SetPower(col,k,a[k+1]);
 for p in pairs do SetConjugate(col,p[1]+1,p[2],a[p[1]+1]*a[p[3]+1]);od;
 SetConjugate(col,n-5,k+1,a[n-5]*a[n+1]);
 P:=GroupByRws(col);a:=Pcgs(P);
 t:=a[k];x:=a[k-1];m:=a[1];
 T:=Subgroup(P,a{[k+2..n+1]});
 L:=Subgroup(P,a{[1..k]}); LM:=Subgroup(P,a{[1..k-1]});
 if q=2 then LD:=TrivialSubgroup(P);V:=[m,x,m*x];
 else LD:=Subgroup(P,[x]);V:=[m,a[2],m*a[2]];fi;
 LN:=ClosureGroup(LD,t);
 M:=ClosureGroup(T,LM);N:=ClosureGroup(T,LN);D:=ClosureGroup(T,LD);
 Assert(0,Size(P)=2^(n+1) and IsElementaryAbelian(T) and IsAbelian(L));
 Assert(0,Intersection(M,N)=D and IsCyclic(P/M) and IsElementaryAbelian(P/N));
 A:=O2Top(T,LD);H:=O2Top(T,L);B:=O2Top(T,LM);F:=O2Top(T,LN);
 C:=Centre(H);KM:=Centre(B);KN:=Centre(F);
 R:=Centre(P);U:=Centre(M);W:=Centre(N);
 Assert(0,A=T and Index(H,B)=4 and Index(H,F)=4 and Index(B,A)=q);
 Assert(0,H=ClosureGroup(M,t^2) and Intersection(H,N)=F and Size(B)=Size(F));
 Assert(0,Index(W,R)=4 and Index(U,R)=4 and IsSubset(C,U) and IsSubset(D,W));
 Assert(0,ClosureGroup(C,W)=KN and ClosureGroup(KM,W)=T);
 Assert(0,Index(Intersection(H,M),B)=2 and Centralizer(KM,x)=C);
 Assert(0,Size(CommutatorSubgroup(KM,Subgroup(P,[x])))=4);
 Assert(0,Size(CommutatorSubgroup(U,N))=4 and Size(CommutatorSubgroup(W,M))=2);
 gs:=[];
 for s in V do
  J:=ClosureGroup(LN,s);g:=ClosureGroup(T,J);
  HG:=O2Top(T,J);KG:=Centre(HG);
  Assert(0,Index(W,Centralizer(W,g))=2 and HG=Intersection(H,g));
  Assert(0,CommutatorSubgroup(KG,g)=CommutatorSubgroup(C,N));
  Add(gs,Size(DerivedSubgroup(g)));
 od;
 Print("local q=",q," |P|=",Size(P)," |Q|=",Index(P,H),
       " |T|=",Size(T)," |C|=",Size(C)," |M',N'|=",
       [Size(DerivedSubgroup(M)),Size(DerivedSubgroup(N))]," |G'|=",gs,"\n");
end;;
O2Local(2);O2Local(4);

# For a nonsplit example the same upper bound uses preimages. The
# maximizing projection B gives a commuting pair (preimage(B), C_T(B)).
O2ExtensionTop:=function(T,X)
 local pi,H,B,J,r;
 pi:=NaturalHomomorphismByNormalSubgroup(X,T);H:=T;
 for B in AllSubgroups(Image(pi)) do
  J:=PreImage(pi,B);r:=Index(T,Centralizer(T,J));
  Assert(0,r>=Size(B));
  if r=Size(B) then H:=ClosureGroup(H,J);fi;
 od;
 return H;
end;;

O2Plane:=function()
 local a,col,p,P,T,x,t,m,l,M,N,D,B,F,H,C,E,L,K,R,Z0,alpha,i,triples,
       g,top,lower,outer,s;
 # x,t,h=t^2,m2,m1,y1,y0,w1,w2,e,u,z,z'
 a:=GeneratorsOfGroup(FreeGroup(13));col:=SingleCollector(a,2);
 SetPower(col,2,a[3]);
 for p in [[5,4,7],[4,1,8],[4,2,8],[8,5,12],[9,4,12],
           [6,1,10],[7,1,12],[6,2,7],[7,2,12],[10,2,12],[11,2,13],[6,3,12]] do
  SetConjugate(col,p[1],p[2],a[p[1]]*a[p[3]]);
 od;
 P:=GroupByRws(col);a:=Pcgs(P);
 T:=Subgroup(P,a{[6..13]});x:=a[1];t:=a[2];m:=a[5];l:=a[4];
 D:=ClosureGroup(T,x); M:=ClosureGroup(D,Subgroup(P,[m,l])); N:=ClosureGroup(D,t);
 Assert(0,Size(P)=8192 and IsElementaryAbelian(T) and IsAbelian(P/T));
 H:=O2ExtensionTop(T,P);B:=O2ExtensionTop(T,M);F:=O2ExtensionTop(T,N);
 Assert(0,H=ClosureGroup(M,t^2) and O2ExtensionTop(T,D)=T and
          B=ClosureGroup(T,Subgroup(P,[m,l])) and F=ClosureGroup(D,t^2));
 alpha:=GroupHomomorphismByImages(B,F,a{[4..13]},a{[6,1,8,10,7,3,9,11,12,13]});
 Assert(0,alpha<>fail and IsBijective(alpha) and t^2 in Image(alpha,T));
 C:=Centre(H);K:=Centre(B);R:=Centre(P);Z0:=Subgroup(P,[a[12]]);
 E:=CommutatorSubgroup(K,Subgroup(P,[x]));L:=CommutatorSubgroup(C,N);
 Assert(0,Size(R)=4 and R=L and Size(E)=4 and E<>L and
          CommutatorSubgroup(E,N)=Z0 and Image(alpha,Z0)=Z0);
 triples:=[];
 for s in [m,l,m*l] do
  g:=ClosureGroup(N,s);top:=O2ExtensionTop(T,g);
  Assert(0,top=Intersection(H,g));
  lower:=CommutatorSubgroup(DerivedSubgroup(top),top);
  outer:=CommutatorSubgroup(DerivedSubgroup(top),g);
  Assert(0,IsSubset(Z0,lower) and (Size(lower)<>1 or outer=Z0));
  Add(triples,[Size(lower),Size(outer)]);
 od;
 Print("nonsplit q=4: B~F, E not central. [third term, outer commutator] ",triples,"\n");
end;;
O2Plane();

# Section 3c: an order-eight central quotient cannot accommodate
# the two distinct abelian maximal subgroups required there.
O2Small:=function()
 local n,i,P,count,one,num;
 count:=0;one:=0;
 for n in [16,32,64] do
  for i in [1..NumberSmallGroups(n)] do
   P:=SmallGroup(n,i);
   if Index(P,Centre(P))<>8 or not IsElementaryAbelian(Centre(P)) then continue;fi;
   count:=count+1;
   num:=Number(MaximalSubgroups(P),IsAbelian);
   Assert(0,num<=1);one:=one+num;
  od;
 od;
 Print("central quotient 8 [tested, with one abelian maximal] ",[count,one],"\n");
end;;
O2Small();

# Section 4a: scalar commutator form in the basis x,h,y0,y1,m,w.
# Allow both possible values on [x,h] and independent cross entries.
O2Forms:=function()
 local z,p,r,b,k,J,row,F,count;
 F:=GF(2);count:=0;
 for row in Tuples(Elements(F),5) do
  z:=row[1];p:=row[2];r:=row[3];b:=row[4];k:=row[5]*p;
  J:=NullMat(6,6,F);
  J[1][2]:=k;J[1][3]:=p;J[1][4]:=z;J[2][4]:=p;
  J[1][5]:=r;J[2][5]:=b;J[5][6]:=z;
  J:=J+TransposedMat(J);
  Assert(0,(RankMat(J)<=2)=(IsZero(z) and IsZero(p)));
  count:=count+1;
 od;
 Print("scalar alternating forms checked ",count,"\n");
end;;
O2Forms();

# Check the cyclic quotient argument on all possible Jordan block lists.
# We omit trivial blocks (their multiplicity has no effect).
O2Jordan:=function(n)
 local h,d,B,parts,tot;
 h:=2^(n-1);tot:=[0,0,0];
 # dim I/I^Q <= 2n by the kernel recursion.
 for d in [1..2*n] do
  for B in Partitions(d) do
   parts:=B+1;
   if Maximum(parts)>2*h or Sum(parts,b->Maximum(0,b-h))<>2 then continue;fi;
   tot[1]:=tot[1]+1;
   # Trivial action on I/I^x means each block has length <= h+1.
   if Maximum(parts)>h+1 then continue;fi;
   tot[2]:=tot[2]+1;
   if not ForAll([1..2*h],j->
       Sum(parts,b->Maximum(0,b-2*j))=Sum(parts,b->Maximum(0,Minimum(h,b)-j))) then continue;fi;
   tot[3]:=tot[3]+1;
   Assert(0,n=1 or (n=2 and parts=[3,3]));
  od;
 od;
 Print("cyclic order ",2^n," [rank-two, trivial quotient, transported] ",tot,"\n");
end;;
for nO2 in [1..6] do O2Jordan(nO2);od;
QUIT;

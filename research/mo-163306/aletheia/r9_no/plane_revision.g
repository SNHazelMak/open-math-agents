SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start9p:=Runtime();;
clock9p:=function()
 if Runtime()-start9p>180000 then Error("CPU cap in plane revision"); fi;
end;;
Central9p:=function()
 local X,V,z,v,a,b,r,S,i,p,q,d,j,num;
 X:=GF(2)^5; V:=BasisVectors(Basis(X)); z:=Zero(X); v:=V[5];
 for r in [1,2] do
  num:=[0,0,0,0]; p:=[z,v,z,z,z]; q:=[v,z,z,z,z];
  if r=2 then p[3]:=v; q[3]:=v; q[4]:=v; fi;
  for i in [1..5] do
   for S in Subspaces(X,5-i) do
    clock9p(); num[1]:=num[1]+1;
    if ForAll(BasisVectors(Basis(S)),x->x*p in S and x*q in S) then
     num[2]:=num[2]+1;
     if not v in S then num[3]:=num[3]+1; fi;
     for d in X do
      a:=d*p+V[1]; b:=d*q+V[2];
      if a*p in S and a*q in S and b*p in S and b*q in S then
       num[4]:=num[4]+1;
       Assert(0,v in S and ForAll(V,x->x*p in S and x*q in S));
      fi;
     od;
    fi;
   od;
  od;
  Print("plane rank ",r," quotients / stable / stable nonzero z / good squares ",num,"\n");
 od;
end;;
Forms9p:=function()
 local V,Z,W,p,q,l,r,s,t,a,b,d,n,c,mat,A,B,nn,nm,k,h;
 V:=Tuples([0,1]*One(GF(2)),2); Z:=Zero(GF(2)); W:=Filtered(V,x->not IsZero(x));
 mat:=function(x)
  return [[Z,x[1],x[2],x[3]],[x[1],Z,x[4],x[5]],[x[2],x[4],Z,x[6]],[x[3],x[5],x[6],Z]];
 end;
 n:=[0,0,0];
 for q in W do
  k:=[q[2],q[1]];
  for p in W do
   for r in V do
    for s in V do
     for t in Tuples([0,1]*One(GF(2)),3) do
      clock9p(); n[1]:=n[1]+1; nn:=0; nm:=0;
      for l in Tuples([0,1]*One(GF(2)),3) do
       a:=l[2]*r+l[3]*p; b:=l[2]*q;
       A:=mat([l[1],a[1],a[2],b[1],b[2],Z]);
       if RankMat(A)=4 then nn:=nn+1; fi;
       a:=[l[1],l[2]]+l[3]*s; b:=l[3]*p;
       B:=mat([Z,a[1],a[2],b[1],b[2],l*t]);
       if RankMat(B)=4 then nm:=nm+1; fi;
      od;
      Assert(0,nm=2);
      if IsZero(p*k) then
       n[2]:=n[2]+1; Assert(0,nn in [0,4]);
      else
       n[3]:=n[3]+1; Assert(0,nn=2);
      fi;
      A:=mat([Z,q[1],q[2],Z,Z,[q[1],q[2],Z]*t]);
      B:=NullspaceMat(A);
      Assert(0,Length(B)=2 and IsZero(B*mat([Z,s[1],s[2],p[1],p[2],t[3]])*TransposedMat(B))=IsZero(p*k));
     od;
    od;
   od;
  od;
 od;
 Print("form pairs / isotropic radical / nonisotropic ",n,"\n");
end;;
Control9p:=function()
 local X,H,F,J,c,g,s,v,Y,d,i,j,gen,u,Q,h,n;
 X:=AbelianGroup(IsPcGroup,[4,4,2,2,2]); g:=ShallowCopy(IndependentGeneratorsOfAbelianGroup(X));
 SortBy(g,x->-Order(x));
 H:=Group(g[1],g[2]^2,g[3],g[4]); F:=Group(g[2],g[1]^2,g[3],g[5]); J:=Intersection(H,F);
 Assert(0,Size(H)=32 and Size(F)=32 and Size(J)=8 and IsElementaryAbelian(J));
 s:=List([g[1],g[4],g[1]*g[4]],h->Size(FrattiniSubgroup(ClosureGroup(F,h))));
 Assert(0,s=[4,2,4]);
 Print("mixed commuting factors: derived Frattini orders ",s,"\n");
 Y:=DirectProduct(DihedralGroup(IsPcGroup,8),CyclicGroup(IsPcGroup,2));
 d:=First(Elements(Y),x->Order(x)=2 and not x in Centre(Y));
 i:=First(Elements(Y),x->Order(x)=4);
 j:=First(Elements(Centre(Y)),x->not x in Group(i));
 gen:=[d,i,j]; n:=0;
 for h in [i,j,i*j] do
  u:=GroupHomomorphismByImages(Y,Y,gen,[d*h,i^(1-2*Int(Order(h)/4)),j]);
  Assert(0,u<>fail and Order(u)=2 and d^-1*Image(u,d)=h and h^2=Comm(h,d) and Image(u,h)=h^-1);
  n:=n+1;
 od;
 Print("nontrivial power controls: directions ",n,"\n");
end;;
Flags9p:=function()
 local i,F,C,T,O,H,J,K,E,L,x,X,n,ids,S,c,pc,a,Y,j;
 ids:=0; n:=[0,0,0,0];
 for i in [1..NrSmallGroups(32)] do
  clock9p(); F:=SmallGroup(32,i); ids:=ids+1; C:=FrattiniSubgroup(F);
  if not Size(C) in [2,4] or Size(DerivedSubgroup(F))>2 then continue; fi;
  S:=NormalSubgroups(F);
  for J in Filtered(S,Y->Size(Y)=8 and IsSubgroup(Y,C)) do
   n[1]:=n[1]+1;
   if IsSubgroup(Centre(F),J) and IsElementaryAbelian(J) then
    n[2]:=n[2]+1;
    for x in GeneratorsOfGroup(F) do
     Assert(0,ForAll(Elements(J),a->(x*a)^2=x^2));
    od;
   fi;
   for K in Filtered(S,Y->Size(Y)=8 and IsSubgroup(Y,C) and Size(Intersection(J,Y))=4) do
    T:=ClosureGroup(K,J);
    Assert(0,Index(F,T)=2); n[3]:=n[3]+1;
    if IsSubgroup(Centre(F),K) and IsSubgroup(Centre(F),J) then
     n[4]:=n[4]+1; Assert(0,IsAbelian(F));
    fi;
   od;
  od;
 od;
 Print("IDs visited ",ids," order-32 flags / central elementary / pairs / both central ",n,"\n");
end;;
Central9p();
Forms9p();
Control9p();
Flags9p();
Print("CPU ms ",Runtime()-start9p," plane revision complete\n");
QUIT_GAP(0);

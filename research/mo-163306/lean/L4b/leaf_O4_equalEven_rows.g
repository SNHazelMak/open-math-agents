# Controls for EE3 cyclic subgroup / EE2 elementary plane arguments.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
EERoots:=G->Number(AsList(G),g->IsOne(g^2));;
EECount:=function(A,st)
 local K,N,T,g,Q,phi,P,y,L,H;
 N:=NormalSubgroups(A);phi:=FrattiniSubgroup(A);
 for K in Filtered(N,B->Size(B)=4 and IsCyclic(B)) do
  H:=First(N,B->Index(A,B)=8 and IsTrivial(Intersection(B,K))
              and IdGroup(A/B)=IdGroup(DihedralGroup(8)));
  if H=fail then continue;fi;
  L:=NaturalHomomorphismByNormalSubgroup(A,K);Q:=Image(L);
  Assert(0,Size(phi)=2*Size(FrattiniSubgroup(Q)));
  Assert(0,EERoots(phi)=2*EERoots(FrattiniSubgroup(Q)));
  y:=Number(AsList(Q),a->IsOne(a^2) and not PreImagesRepresentative(L,a) in Centralizer(A,K));
  Assert(0,EERoots(A)=2*EERoots(Q)+2*y);st[1]:=st[1]+1;
  if y>0 then st[2]:=st[2]+1;fi;
 od;
 for K in Filtered(N,B->Size(B)=4 and not IsCyclic(B) and not IsSubgroup(Centre(A),B)) do
  H:=First(N,B->Index(A,B)=8 and IsTrivial(Intersection(B,K))
              and IdGroup(A/B)=IdGroup(DihedralGroup(8)));
  if H=fail then continue;fi;
  Q:=A/K;
  Assert(0,EERoots(A)>2*EERoots(Q));st[4]:=st[4]+1;
 od;
 for T in MaximalSubgroups(A) do
  P:=FrattiniSubgroup(T);
  if Index(phi,P)<>2 or EERoots(phi)<>2*EERoots(P) then continue;fi;
  g:=First(AsList(A),a->not a in T);
  if g^2 in P then continue;fi;
  Assert(0,ForAny(AsList(P),x->IsOne((g^2*x)^2)));
  st[3]:=st[3]+1;
 od;
end;;

EEAc:=function()
 local G,g,b,p,u,z,U,V,n,s,r,v,t,w,d,l,m,j,h,st,candidates;
 G:=AbelianGroup(IsPcGroup,[8,2,2,2]);g:=GeneratorsOfGroup(G);
 b:=g[1];p:=g[2];u:=g[3];z:=g[4];U:=Group(u,z,b^4);V:=ClosureGroup(U,p);
 st:=[0,0];
 candidates:=[];
 for w in AsList(U) do for d in AsList(U) do
  if IsOne(w) or IsOne(d) or w=d then continue;fi;
  Add(candidates,GroupHomomorphismByImages(G,G,g,[b*d,p*w,u,z]));
 od;od;
 for n in [1,3] do for s in AsList(V) do for r in AsList(U) do
  t:=GroupHomomorphismByImages(G,G,g,[b^n*s,p*r,u*z,z]);
  Assert(0,IsBijective(t) and Image(t^2,b)=b*s^-1*Image(t,s));
  if Image(t^2,p)=p or Size(Set(AsList(G),x->x^-1*Image(t^2,x)))<>4 then continue;fi;
  st[1]:=st[1]+1;Assert(0,not s in U and Image(t^2,p)=p*z);
  for l in candidates do
   if ForAll(g,x->Image(t,Image(l,x))=Image(l,Image(t,x))) then
    Assert(0,Image(l,p)=p*z);st[2]:=st[2]+1;
   fi;
  od;
 od;od;od;
 Print("[long-generator actions, commuting rank-two partners] ",st,"\n");
end;;

EEFixed:=function()
 local A,p,r,l,s,m,a,w,z,st,alpha;
 A:=AsList(GF(2)^3);alpha:=First(A,x->not IsZero(x));
 st:=[0,0];
 # Three rows of the restrictions to the two fixed input planes.
 for p in AsList(GF(2)^2) do for r in AsList(GF(2)^2) do
 for w in A do for z in A do
  if ForAny([[p,w],[r,z],[p+r,w+z]],x->
      RankMat([x[1][1]*alpha,x[1][2]*alpha,x[2]])<2) then continue;fi;
  Assert(0,RankMat([p,r])=2 and RankMat([alpha,w,z])=3);st[1]:=st[1]+1;
 od;od;od;od;
 # A pair of ternary-to-binary surjections and its sum.
 A:=Filtered(AsList(GF(2)^6),x->RankMat([x{[1..3]},x{[4..6]}])=2);
 A:=List(A,x->[x{[1..3]},x{[4..6]}]);
 for l in A do for m in A do
  s:=l+m;
  if RankMat(s)<>2 or RankMat(Concatenation(l,m))<>3 then continue;fi;
  a:=List([l,m,s],x->NullspaceMat(TransposedMat(x))[1]);
  Assert(0,RankMat(a)=3 and Size(Set([m*a[1],l*a[2],m*a[3]]))=3);
  st[2]:=st[2]+1;
 od;od;
 Print("[full fixed-plane controls, three distinct kernel controls] ",st,"\n");
end;;

EEFinal:=function()
 local n,i,A,st,gl,id,D,count,C;
 st:=[0,0,0,0];
 for n in [8,16,32,64,128] do for i in [1..NumberSmallGroups(n)] do
  if n>=64 and i mod (n/8)<>0 then continue;fi;
  A:=SmallGroup(n,i);EECount(A,st);
 od;od;
 Print("[dihedral quotient controls,strict root excess,Frattini witnesses,Klein four] ",st,"\n");
 EEAc();EEFixed();
 gl:=GL(3,2);id:=One(gl);count:=0;
 for D in AsList(gl) do
  if RankMat(D+id)<>3 then continue;fi;
  Assert(0,TraceMat(D)<>TraceMat(D+id));count:=count+1;
 od;
 Print("irreducible pencils up to normalizing the first matrix: ",count,"\n");
end;;
EEFinal();
QUIT;

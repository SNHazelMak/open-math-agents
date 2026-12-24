SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Order-two kernel, including non-elementary nonabelian test groups.
O2Nil := function()
 local n,j,G,H,k,f,I,A,B,L,l,g,C,D,ct;
 ct:=[0,0,0,0];
 for n in [2,4,8,16] do
  for j in [1..NrSmallGroups(n)] do
   G:=SmallGroup(n,j);
   for H in MaximalSubgroups(G) do
    for k in Filtered(NormalSubgroups(G),K->Size(K)=2) do
     f:=NaturalHomomorphismByNormalSubgroup(G,k);
     I:=IsomorphismGroups(Image(f),H);
     if I=fail then continue;fi;
     for A in List([1..Minimum(3,Size(AutomorphismGroup(H)))],
                   i->Elements(AutomorphismGroup(H))[i]) do
      B:=GroupHomomorphismByFunction(G,G,g->Image(A,Image(I,Image(f,g))));
      L:=TrivialSubgroup(G);l:=0;
      repeat
       C:=L;L:=PreImage(B,L);l:=l+1;
       Assert(0,Size(L)=2*Size(C) and IsSubgroup(H,C));
       for g in Difference(Elements(L),Elements(C)) do
        if g in H then
         D:=PreImages(B,g);
         Assert(0,ForAll(D,d->not d in L and Image(B,d)=g));
        fi;
       od;
      until not IsSubgroup(H,L);
      Assert(0,PreImage(B,L)=L and Intersection(L,H)=C);
      ct[1]:=ct[1]+1;
      if not IsElementaryAbelian(G) then ct[2]:=ct[2]+1;fi;
      if not IsAbelian(G) then ct[3]:=ct[3]+1;fi;
      if l>=3 then ct[4]:=ct[4]+1;fi;
     od;
    od;
   od;
  od;
  Print("nil through ",n," maps,nonel,nonab,long ",ct,"\n");
 od;
end;;

# Contact over a scalar pre-contact layer.  The two last-layer
# generators are s,x (or s,sx), with dual coordinates y,w.
O2Contact:=function()
 local t,k,a,r,G,T,A,S,Y,old,c,b,e,x,s,h,y,w,u,z,v,es,I,F,J,K,
   g,pair,cc,cosets,q,m,ms,plane,sec,dirs,ct;
 for t in [1,2,3] do
  # [y,s]=b, [w,x]=c; [y,x]=b (two tight lines) or e (one).
  # The first factor is a separate D8 with colour z.
  a:=GeneratorsOfGroup(FreeGroup(10));
  r:=SingleCollector(a,2);
  SetConjugate(r,2,1,a[2]*a[10]);
  SetConjugate(r,5,3,a[5]*a[7]);
  if t=1 then k:=7;else k:=9;fi;
  SetConjugate(r,5,4,a[5]*a[k]);
  if t=3 then k:=7;else k:=8;fi;
  SetConjugate(r,6,4,a[6]*a[k]);
  if t=1 then SetConjugate(r,4,3,a[4]*a[7]);SetPower(r,4,a[7]);fi;
  G:=GroupByRws(r);a:=AsList(Pcgs(G));
  u:=a[1];v:=a[2];s:=a[3];x:=a[4];y:=a[5];w:=a[6];
  b:=a[7];c:=a[8];e:=a[9];z:=a[10];
  A:=Subgroup(G,a{[1,2,5,6,7,8,9,10]});T:=Centre(A);
  old:=Group(u);F:=Centralizer(G,old);
  Assert(0,Size(G)=1024 and Size(T)=64 and Size(CommutatorSubgroup(old,G))=2);
  Assert(0,Size(CommutatorSubgroup(Group(s),G))=2);
  ct:=[0,0,0,0];
  for g in [x,s*x] do
   for h in RightCoset(A,g) do
    if Order(h)<>2 then continue;fi;
    for q in [u,v] do
     I:=ClosureGroup(Centralizer(T,h),Group(h,q));
     if Size(I)<>128 or not IsElementaryAbelian(I) then continue;fi;
     J:=ClosureGroup(Centralizer(I,u),u);
     Assert(0,Size(J)=Size(I) and IsElementaryAbelian(J) and
       IsSubgroup(F,J) and ClosureGroup(A,I)=ClosureGroup(A,J));
     ct[1]:=ct[1]+1;
     if not IsSubgroup(F,I) then ct[2]:=ct[2]+1;fi;
     if g=s*x then
      Assert(0,t=1);
      K:=ClosureGroup(Centralizer(J,s),s);
      Assert(0,Size(K)=Size(J) and IsElementaryAbelian(K) and ClosureGroup(A,K)=G);
      Assert(0,ForAny(Elements(K),d->d in RightCoset(A,x) and Order(d)=2));
      ct[3]:=ct[3]+1;
     fi;
    od;
   od;
  od;
  # Explicit whole-plane maximum with a nontrivial first retraction.
  for h in [u,v] do
   if t=1 then g:=x*y;else g:=x;fi;
   I:=Group(h,s,g,a[7],a[8],a[9],a[10]);
   J:=ClosureGroup(Centralizer(I,u),u);
   Assert(0,Size(I)=128 and IsElementaryAbelian(I) and Size(J)=Size(I)
     and IsElementaryAbelian(J) and IsSubgroup(F,J) and ClosureGroup(A,J)=G);
   ct[4]:=ct[4]+1;
  od;
  for h in Elements(F) do
   Assert(0,(h*s)^2 in RightCoset(Group(b),h^2));
  od;
  Print("contact ",t," max,changed,forced-plane,whole ",ct,"\n");
 od;
end;;
O2Nil();
O2Contact();
QUIT;

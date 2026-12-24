SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Screen of the CD lemmas L2/L3 of L6/leaf_O4_equalMixed_draft.md.
wt:=function(G,A) return Size(A)*Size(Centralizer(G,A)); end;;
CDdata:=function(G)
 local cls,m,mem;
 cls:=List(ConjugacyClassesSubgroups(G),Representative);
 m:=Maximum(List(cls,A->wt(G,A)));
 mem:=Concatenation(List(Filtered(ConjugacyClassesSubgroups(G),c->wt(G,Representative(c))=m),AsList));
 return [m,mem];
end;;
st:=[0,0,0,0];;
for n in [32,64] do
 for i in [1..NrSmallGroups(n)] do
  if n=64 and i mod 3<>0 then continue; fi;
  G:=SmallGroup(n,i);
  if IsAbelian(G) then continue; fi;
  d:=CDdata(G); m:=d[1];
  # S2: two normal members
  nm:=Filtered(d[2],A->IsNormal(G,A) and IsSubgroup(A,Centralizer(G,A)));
  for H in nm do for J in nm do
   HJ:=ClosureGroup(H,J); I:=Intersection(Centre(H),Centre(J));
   Assert(0,Centralizer(G,HJ)=I and IsSubgroup(Centralizer(G,I),HJ));
   Assert(0,Index(G,HJ)<=Index(I,Intersection(I,Centre(G))));
   st[3]:=st[3]+1;
  od; od;
  # S1: normal subgroups M with m(M)=m(G)
  for M in NormalSubgroups(G) do
   if M=G or Size(M)<4 then continue; fi;
   dm:=CDdata(M);
   if dm[1]<>m then continue; fi;
   Hm:=dm[2][1]; for A in dm[2] do Hm:=ClosureGroup(Hm,A); od;
   B:=Centre(Hm);
   Assert(0,Hm in d[2] and Centralizer(G,B)=Hm);
   for Y in IntermediateSubgroups(G,Hm).subgroups do
    Assert(0,Index(Y,Hm)<=Index(B,Intersection(B,Centralizer(G,Y))));
    Assert(0,(Index(Y,Hm)=Index(B,Intersection(B,Centralizer(G,Y))))=(Y in d[2]));
    st[2]:=st[2]+1;
   od;
   st[1]:=st[1]+1;
  od;
  st[4]:=st[4]+1;
 od;
od;
Print("groups, M with m(M)=m(G), Y tests, member pairs: ",[st[4],st[1],st[2],st[3]],"\n");
QUIT;

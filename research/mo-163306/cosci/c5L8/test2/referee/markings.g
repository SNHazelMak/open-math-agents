SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
BZ:=X->Omega(Centre(X),2,1);;
Screen:=function(o)
 local counts,quot,idx,p,ds,cy,el,n,m,d,u,w,r,lines,dims,ix,ab,matched,t,y,z;
 counts:=[ [0,0,0,0,0], [0,0,0,0,0] ]; quot:=[0,0,0,0];
 for idx in [1..NumberSmallGroups(o)] do
  p:=SmallGroup(o,idx);
  ab:=1; if IsAbelian(p) then ab:=2; fi;
  if Exponent(p/DerivedSubgroup(p))<4 then continue; fi;
  ds:=Filtered(NormalSubgroups(p),x->Index(p,x)=4);
  cy:=Filtered(ds,x->Exponent(p/x)=4); el:=Difference(ds,cy);
  for n in el do
   w:=BZ(n); r:=BZ(p);
   for m in cy do
    d:=Intersection(m,n); if Size(d)*16<>o then continue; fi;
    if IdGroup(m)<>IdGroup(n) then continue; fi;
    counts[ab][1]:=counts[ab][1]+1;
    if not IsSubset(d,w) then counts[ab][2]:=counts[ab][2]+1; continue; fi;
    lines:=Filtered(MaximalSubgroups(p),x->IsSubset(x,n));
    dims:=List(lines,x->Log(Index(w,Centralizer(w,x)),2));
    ix:=Log(Index(w,Intersection(r,w)),2);
    if ix=0 then counts[ab][3]:=counts[ab][3]+1; fi;
    if ix=1 and Size(Set(dims))>1 then counts[ab][4]:=counts[ab][4]+1; fi;
    if ix=1 and Set(dims)=[1] then counts[ab][5]:=counts[ab][5]+1; fi;
    if IsSubset(d,r) and Set(dims)=[ix] then
     quot[1]:=quot[1]+1;
     if ForAll(lines,x->BZ(x)=r) then
      quot[2]:=quot[2]+1; u:=BZ(m);
      if r=u and r=w then
       quot[3]:=quot[3]+1;
       Assert(0,IdGroup(m/r)=IdGroup(n/r));
       for t in Combinations(lines,2) do
        if IdGroup(t[1])=IdGroup(t[2]) then
         Assert(0,IdGroup(t[1]/r)=IdGroup(t[2]/r)); quot[4]:=quot[4]+1;
        fi;
       od;
      fi;
     fi;
    fi;
   od;
  od;
 od;
 Print(o," [nonabelian, abelian] columns=total,escape,r0,r1-variable,r1-all1: ",counts,"; equal rank actual R, common B, kernel descent, line-pair descent: ",quot,"\n");
end;;
for o in [16,32,64,128] do Screen(o); od;
QUIT;

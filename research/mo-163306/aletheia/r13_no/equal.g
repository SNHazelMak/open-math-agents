SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Equal13:=function()
  local n,k,p,v,a,b,w,t,j,x,y,g,f,z,h,m,c,l,r,s,d,e,u,i,q;
  n:=[0,0,0,0,0,0]; k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  for a in Tuples(p,2) do for b in Tuples(p,2) do
    if IsZero(a) then continue; fi;
    w:=List(v,x->Number([x*a,x*b],y->not IsZero(y)));
    if Length(Set(w))=1 and (RankMat(a)<>2 or RankMat(b)=1) then Error("sum"); fi;
    n[1]:=n[1]+1;
  od; od;
  for a in Tuples(p,2) do for b in Tuples(p,2) do
    if IsZero(a) or IsZero(b) then continue; fi;
    if RankMat(a)=2 and RankMat(b)=2 and RankMat(a*b)<>2 then Error("action"); fi;
    n[2]:=n[2]+1;
  od; od;
  for f in [AbelianGroup([4,2,2]),ElementaryAbelianGroup(16)] do
    for j in AllSubgroups(f) do
      if Size(j)<>4 or not IsElementaryAbelian(f/j) then continue; fi;
      h:=Filtered(MaximalSubgroups(f),x->IsSubgroup(x,j));
      if Length(h)<>3 or Union(List(h,Elements))<>AsSet(Elements(f)) then Error("cover"); fi;
      if Size(FrattiniSubgroup(f))>1 and IsElementaryAbelian(j) and Number(h,x->Size(FrattiniSubgroup(x))=2)<>2 then Error("squares"); fi;
      n[3]:=n[3]+1;
    od;
  od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); z:=Center(g); h:=DerivedSubgroup(g);
    if not IsSubgroup(z,CommutatorSubgroup(h,g)) or Exponent(h)<>2 then continue; fi;
    for d in GeneratorsOfGroup(g) do for e in GeneratorsOfGroup(g) do
      if Comm(d^2,e)<>Comm(Comm(d,e),d) then Error("square commutator"); fi;
      n[4]:=n[4]+1;
      for u in GeneratorsOfGroup(g) do
        if Comm(d,e) in z and Comm(Comm(e,u),d)=One(g) and Comm(Comm(d,u),e)<>One(g) then Error("central pair"); fi;
        n[5]:=n[5]+1;
      od;
    od; od;
  od;
  g:=ElementaryAbelianGroup(8);
  for j in MaximalSubgroups(g) do
    for a in MaximalSubgroups(j) do
      if Index(g,a)<>4 then Error("index"); fi;
      for h in MaximalSubgroups(g) do
        if not IsSubgroup(h,a) and Size(ClosureGroup(h,a))<>8 then Error("rank"); fi;
        n[6]:=n[6]+1;
      od;
    od;
  od;
  Print("rank profiles, invertible actions, covers, squares, central pairs, planes ",n,"\n");
end;;
Equal13();
Print("DONE equal\n");
QUIT;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Short13:=function()
  local k,z,u,v,p,t,q,w,r,x,y,d,e,f,b,j,l,a,g,h,i,m,c,n,s;
  k:=GF(2); z:=Zero(k); u:=One(k); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  n:=List([1..7],x->0);
  for x in v do for y in p do
    if Length(Filtered(v,i->i*x<>z))+Length(Filtered(v,i->i*y<>z)) in [0,3,6] then Error("square count"); fi;
    n[1]:=n[1]+1;
  od; od;
  for x in Elements(k^3) do
    if IsZero(x) then continue; fi;
    a:=List(Elements(k^3),y->[x[1]*y[2]+x[2]*y[1],x[2]*y[3]+x[3]*y[2],x[1]*y[3]+x[3]*y[1]]);
    if RankMat(a)<>2 then Error("universal contraction"); fi;
    n[2]:=n[2]+1;
  od;
  for x in p do for y in p do for w in [z,u] do for b in p do
    # x: character, y: k, w: commutator, b: b_e, alpha(v)=v[1].
    if ForAll(v,i->(i*x)*w=i*b and (i*x)*y=i[1]*b) then
      n[3]:=n[3]+1;
      if not IsZero(x) and IsZero(w) and (not IsZero(y) or not IsZero(b)) then Error("row8 character"); fi;
      if not IsZero(x) and w=u and IsZero(b) then Error("row8 commutator"); fi;
    fi;
  od; od; od; od;
  for x in v do for w in [z,u] do for b in p do
    if ForAll(v,i->i*x+w*i[1]=i[1]*b[1] and i[1]*b[2]=z) then
      if x<>[u,z] or b[1]<>u+w then Error("row8 outside"); fi;
      n[4]:=n[4]+1;
    fi;
  od; od; od;
  for a in Tuples(p,2) do
    if ForAll(v,i->i*a*i=z) then
      if a[1][2]<>a[2][1] then Error("polar"); fi;
      n[5]:=n[5]+1;
    fi;
  od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); h:=DerivedSubgroup(g);
    if Exponent(h)<>2 or not IsSubgroup(Center(g),CommutatorSubgroup(h,g)) then continue; fi;
    for x in GeneratorsOfGroup(g) do for y in GeneratorsOfGroup(g) do for d in GeneratorsOfGroup(g) do
      if Comm(Comm(x,y),d)<>Comm(Comm(d,x),y)*Comm(Comm(d,y),x) then Error("triple"); fi;
      n[6]:=n[6]+1;
    od; od; od;
    for m in MaximalSubgroups(g) do
      if not IsSubgroup(Center(g),DerivedSubgroup(m)) then continue; fi;
      for t in GeneratorsOfGroup(g) do for d in GeneratorsOfGroup(m) do for e in GeneratorsOfGroup(m) do
        if Comm(Comm(d,t),e)<>Comm(Comm(e,t),d) then Error("fixed commutator"); fi;
        n[7]:=n[7]+1;
      od; od; od;
    od;
  od;
  Print("squares, contraction, character, outside, polar, triple, fixed commutator ",n,"\n");
  n:=[0,0,0];
  g:=ElementaryAbelianGroup(16);
  for j in MaximalSubgroups(g) do
    for a in MaximalSubgroups(j) do for b in MaximalSubgroups(j) do
      if a=b then continue; fi;
      if Size(Intersection(a,b))<>2 or ClosureGroup(a,b)<>j then Error("short planes"); fi;
      n[1]:=n[1]+1;
    od; od;
    for c in MaximalSubgroups(j) do for h in MaximalSubgroups(c) do
      for a in MaximalSubgroups(j) do
        if IsSubgroup(a,h) then continue; fi;
        if ClosureGroup(h,a)<>j or Size(Intersection(h,a))<>1 then Error("long complement"); fi;
        n[2]:=n[2]+1;
      od;
    od; od;
  od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); h:=DerivedSubgroup(g);
    c:=ClosureGroup(FrattiniSubgroup(h),CommutatorSubgroup(h,g));
    if Size(c)<>4 then continue; fi;
    for a in MaximalSubgroups(c) do
      if not IsNormal(g,a) then continue; fi;
      if not IsSubgroup(a,CommutatorSubgroup(c,g)) or not IsSubgroup(a,FrattiniSubgroup(c)) then Error("second layer"); fi;
      q:=NaturalHomomorphismByNormalSubgroup(g,a);
      if ClosureGroup(FrattiniSubgroup(Image(q,h)),CommutatorSubgroup(Image(q,h),Image(q)))<>Image(q,c) then Error("quotient"); fi;
      n[3]:=n[3]+1;
    od;
  od;
  Print("short planes, long complements, second layer ",n,"\n");
end;;
Short13();
Print("DONE short\n");
QUIT;

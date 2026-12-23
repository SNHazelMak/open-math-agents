SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

Residual13:=function()
  local k,w,v,p,n,a,b,c,d,e,f,g,h,i,j,l,m,o,r,s,t,u,x,y,z;
  k:=GF(2); w:=IdentityMat(3,k); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  n:=[0,0,0,0,0,0,0];
  # Short row 8: K has dimension two in J; either outside group
  # contains a vector outside J and has dimension at most three.
  for a in Tuples(Elements(k^3),2) do
    for b in Tuples(Elements(k^3),2) do
      if not ForAll([1,2],i->RankMat([w[1],w[2],a[i],b[i]])=2) then continue; fi;
      if RankMat(Concatenation([w[1],w[2]],a,b))<>2 then Error("inside span"); fi;
      n[1]:=n[1]+1;
    od;
  od;
  # Rank-two squares of H have one value in the intersection with K.
  for a in Tuples(p,2) do
    if RankMat(a)<>2 then continue; fi;
    for b in v do
      if Number(v,x->IsZero((x*a)*b))<>1 then Error("square line"); fi;
      n[2]:=n[2]+1;
    od;
  od;
  for a in v do for b in p do
    s:=List(v,x->Number([a,b],y->not IsZero(x*y)));
    if Length(Set(s))=1 then Error("two contributions"); fi;
    n[3]:=n[3]+1;
  od; od;
  # The two possible abelian derived groups with nonzero squares.
  for h in [AbelianGroup([4,2,2,2]),AbelianGroup([4,4,2])] do
    f:=FrattiniSubgroup(h);
    for j in AllSubgroups(h) do
      if Size(j)<>8 or not IsElementaryAbelian(j) or not IsElementaryAbelian(h/j) then continue; fi;
      if Size(f)=4 and j<>Omega(h,2,1) then Error("common two-torsion"); fi;
      t:=Filtered(MaximalSubgroups(h),x->IsSubgroup(x,j));
      if Size(f)=2 and Number(t,x->Size(FrattiniSubgroup(x))=2)<>2 then Error("plane squares"); fi;
      for o in t do
        if Size(f)=2 and IsElementaryAbelian(o) and ForAny(Elements(h),x->not x in o and Order(x)<>4) then Error("long square"); fi;
      od;
      n[4]:=n[4]+1;
    od;
  od;
  # Central elementary displacement: the short commutator rule is
  # transported and contains the commutators from any short subgroup.
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); h:=DerivedSubgroup(g);
    if IsTrivial(h) or not IsAbelian(h) then continue; fi;
    o:=Subgroup(g,Filtered(Elements(g),x->x^2 in h));
    r:=ClosureGroup(CommutatorSubgroup(h,o),FrattiniSubgroup(h));
    for d in MaximalSubgroups(g) do
      if IsSubgroup(o,d) and not IsSubgroup(r,CommutatorSubgroup(h,d)) then Error("short rule"); fi;
      for a in GeneratorsOfGroup(d) do for b in GeneratorsOfGroup(d) do
        for t in GeneratorsOfGroup(g) do
          if Comm(a,t)<>One(g) and not Comm(a,t) in Center(g) then continue; fi;
          if Comm(Comm(a,b),Comm(b,t))<>One(g) then continue; fi;
          if Comm(a,Comm(b,t))<>Comm(Comm(a,b),t) then Error("conjugation"); fi;
          n[5]:=n[5]+1;
        od;
      od; od;
    od;
    x:=First(GeneratorsOfGroup(g),x->not x in h);
    if x=fail then continue; fi;
    for y in GeneratorsOfGroup(g) do
      if Order(y)<>2 then continue; fi;
      a:=Comm(x,y);
      if Comm(x^2,y)<>a^x*a or a^y<>a^-1 then Error("shift"); fi;
      n[6]:=n[6]+1;
    od;
    n[7]:=n[7]+1;
  od;
  Print("short intersections, rank-two squares, shifted counts, abelian sections, conjugations, shifts, groups ",n,"\n");
  n:=[0,0,0];
  for a in Tuples(p,2) do for b in Tuples(p,2) do
    if IsZero(a) or IsZero(b) or a=b or RankMat(Concatenation(a,b))<>2 then continue; fi;
    for c in v do
      r:=Filtered(v,x->not IsZero(x*c));
      t:=List(r,x->x[1]*a+x[2]*b);
      if RankMat(Concatenation(t))<>2 then Error("acting span"); fi;
      for d in v do
        if ForAll(t,x->IsZero(x*d)) then Error("acting functional"); fi;
        n[1]:=n[1]+1;
      od;
    od;
  od; od;
  for a in Tuples(p,2) do
    if RankMat(a)<2 and ForAll(v,x->not IsZero(x*a)) then Error("third layer"); fi;
    for b in Tuples(p,2) do
      if RankMat(b)<>2 then continue; fi;
      if ForAll(v,x->not IsZero(x*a)) and RankMat(b*a)<>2 then Error("third layer rank"); fi;
      n[2]:=n[2]+1;
    od;
  od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); h:=DerivedSubgroup(g);
    if Exponent(h)<>2 or not IsSubgroup(Center(g),CommutatorSubgroup(h,g)) then continue; fi;
    for d in GeneratorsOfGroup(g) do for t in GeneratorsOfGroup(g) do
      if Comm(d^2,t)<>Comm(Comm(d,t),d) then Error("diagonal"); fi;
      if Comm(t,d^2)<>Comm(Comm(t,d),d) then Error("other diagonal"); fi;
      n[3]:=n[3]+1;
    od; od;
  od;
  Print("acting directions, third layer rank, diagonal transport ",n,"\n");
end;;
Residual13();
Print("DONE residual\n");
QUIT;

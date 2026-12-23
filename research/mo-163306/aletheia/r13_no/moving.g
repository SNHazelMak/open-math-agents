SizeScreen([4000,24]);;
MovingTest:=function()
  local k,u,e,p,a,b,c,i,j,s,t,z,v,w,lin,zero,one,q,g,h,o,r,l,
        n,grp,f,m,x,y,d,sub,act,phi,derived,flag,y0,x0,h0,rep;
  n:=List([1..10],i->0); k:=GF(2); one:=One(k); zero:=Zero(k);
  phi:=FrattiniSubgroup; derived:=DerivedSubgroup;
  for i in [1..NrSmallGroups(64)] do
    grp:=SmallGroup(64,i);
    for m in MaximalSubgroups(grp) do
      f:=derived(m);
      if Size(f)<2 or not IsElementaryAbelian(f) then continue; fi;
      c:=CommutatorSubgroup(f,m);
      if Size(c)>2 then continue; fi;
      g:=First(Elements(grp),x->Order(x)=2 and not x in m);
      if g=fail then continue; fi;
      for x in GeneratorsOfGroup(m) do
        a:=Comm(x,g); w:=Comm(x^2,g);
        if a^2 in f then
          if not w in f or w^g<>w or Comm(x^4,g)<>One(grp) then Error("shift"); fi;
          n[1]:=n[1]+1;
        fi;
        for y in GeneratorsOfGroup(m) do
          if Comm(x^2,y)<>Comm(Comm(x,y),x) then Error("square"); fi;
          n[2]:=n[2]+1;
        od;
      od;
      for d in MaximalSubgroups(m) do
        if not IsNormal(grp,d) then continue; fi;
        t:=First(Elements(m),x->not x in d); a:=Comm(t,g);
        if IsSubgroup(Center(grp),CommutatorSubgroup(f,grp)) and Comm(a, f.1)<>One(grp) then Error("derived"); fi;
        if IsSubgroup(Centralizer(grp,f),Group(a)) then
          for y in GeneratorsOfGroup(d) do
            if Comm(a,y) in Center(grp) and Size(CommutatorSubgroup(f,Group(y)))>1
              and not Comm(Comm(t,g),t) in Centralizer(grp,y) then Error("conjugate"); fi;
            n[3]:=n[3]+1;
          od;
        fi;
        if IsSubgroup(Centralizer(grp,f),d) and Size(c)=2 then
          if Centralizer(m,f)<>d or not IsSubgroup(Center(m),derived(d)) then Error("cyclic"); fi;
          n[4]:=n[4]+1;
        fi;
      od;
    od;
  od;
  # Regular and nonregular alternating tables, testing the fixed difference on E.
  for i in [3..5] do
    e:=Elements(k^i);
    for a in Filtered(e,v->not IsZero(v)) do
      for b in e do
        if RankMat([a,b])=2 then continue; fi;
        if not IsZero(b) and b<>a then Error("rank-one table"); fi;
        for j in [1..i] do
          if a[j]=one and b[j]=zero and not IsZero(b) then Error("regular"); fi;
          n[5]:=n[5]+1;
        od;
      od;
    od;
  od;
  # Quotient F/(K K_M) of dimension 2: three distinct lines,
  # an inactive shear and two active shears fixing the other two lines.
  e:=Elements(k^2); p:=Filtered(e,v->not IsZero(v));
  for a in p do for b in p do
    if a=b then continue; fi;
    x:=First(p,v->IsZero(a*v));
    y:=First(p,v->IsZero(b*v));
    for z in p do
      if not IsZero((x+y)*z) then continue; fi;
      if RankMat([b,z])<>2 or IsZero(a*y) then Error("active"); fi;
      for l in p do
        if Number([a,b,z],v->IsZero(v*l))<>1 then Error("odd"); fi;
        n[6]:=n[6]+1;
      od;
    od;
  od; od;
  # For |F|=32 test the two different fixed hyperplanes on J.
  e:=Elements(k^4); p:=Filtered(e,v->not IsZero(v));
  for a in p do for b in p do
    if a=b then continue; fi;
    sub:=Filtered(e,v->IsZero(a*v) and IsZero(b*v));
    if Length(sub)<>4 then Error("two fixed subspaces"); fi;
    for c in Filtered(sub,v->not IsZero(v)) do
      for s in Filtered(sub,v->not IsZero(v) and v<>c) do
        for u in sub do
          if RankMat([s,u])=2 and not c in Filtered(sub,v->v=s or v=u or v=s+u) then Error("intersection"); fi;
          n[7]:=n[7]+1;
        od;
      od;
    od;
  od; od;
  # Two independent linear mixed functionals, all three maps rank one.
  for i in [2..4] do
    e:=Filtered(Elements(k^i),v->not IsZero(v));
    for a in e do for b in e do
      if a=b then continue; fi;
      for x in Filtered(Elements(k^3),v->v[1]=one) do
        for y in Filtered(Elements(k^3),v->v[1]=one) do
          if RankMat(TransposedMat([a])*[x]+TransposedMat([b])*[y])<>1 then continue; fi;
          if x<>y then Error("common line"); fi;
          n[8]:=n[8]+1;
        od;
      od;
    od; od;
  od;
  # An abelian kernel of order 32, index-two J and a square line.
  for i in [16,32] do
    for h in Filtered(AllSmallGroups(Size,i,IsAbelian,true),v->Size(phi(v))=2) do
      for j in MaximalSubgroups(h) do
        if not IsElementaryAbelian(j) then continue; fi;
        if ForAny(Elements(h),v->(v^2=One(h))<>(v in j)) then Error("square kernel"); fi;
        n[9]:=n[9]+1;
      od;
    od;
  od;
  for a in p do for b in p do
    if a=b then continue; fi;
    for v in p do
      if IsZero(a*v) and not IsZero(b*v) and not IsZero((a+b)*v+one) then Error("character"); fi;
      n[10]:=n[10]+1;
    od;
  od; od;
  Print("shift, square, conjugation, cyclic, regular, odd, centres, mixed, square kernel, character ",n,"\n");
end;;
MovingTest();
Print("DONE moving\n");
QUIT;

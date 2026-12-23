SizeScreen([4000,24]);;
Long13:=function()
  local k,p,v,mats,a,b,r,d,e,u,q,x,y,i,j,l,g,h,z,one,zero,t,n,act,vec,w,c,f,ys;
  n:=List([1..8],i->0); k:=GF(2); zero:=Zero(k); one:=One(k);
  p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  mats:=List(Tuples(p,2),r->r*one);
  for a in mats do for b in mats do
    if IsZero(a) or IsZero(b) or a=b or RankMat(Concatenation(a,b))<>2 then continue; fi;
    r:=[a,b,a+b];
    for q in mats do
      if ForAll(r,t->ForAll(p,d->IsZero((d*t)*(d*q)))) then
        if not IsZero(q) then Error("alternating"); fi;
        n[1]:=n[1]+1;
      fi;
    od;
    for l in v do
      i:=First(r,t->not IsZero(t*l));
      j:=First(p,d->not IsZero(d*i*l));
      if RankMat(Filtered(p,d->not IsZero(d*i*l)))<>2 or
        Length(Filtered(r,t->not IsZero(j*t*l)))<>2 then Error("generation"); fi;
      n[2]:=n[2]+1;
    od;
    for x in p do for y in p do
      if not IsZero(a*x) or not IsZero(b*y) or not IsZero((a+b)*(x+y)) then continue; fi;
      if (IsZero(x) or IsZero(y) or x=y) and x<>y then Error("inversion"); fi;
      if (IsZero(x) or IsZero(y) or x=y) and (not IsZero(x) or not IsZero(y)) then Error("pair"); fi;
      n[3]:=n[3]+1;
    od; od;
    for d in v do
      if RankMat([d*a,d*b])<=1 and RankMat(a)=1 and RankMat(b)=1 and RankMat(a+b)=1 then
        if not IsZero(d*a) or not IsZero(d*b) then Error("row8"); fi;
        n[4]:=n[4]+1;
      fi;
    od;
  od; od;
  for i in [2,3,4] do
    vec:=Filtered(Elements(k^i),x->not IsZero(x));
    for a in vec do for b in vec do
      if TransposedMat([a])*[b]<>TransposedMat([b])*[a] then continue; fi;
      if a<>b or ForAll(IdentityMat(i,k),x->IsZero((a*x)*(b*x))) then Error("symmetric action"); fi;
      n[5]:=n[5]+1;
    od; od;
  od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i);
    h:=DerivedSubgroup(g);
    c:=ClosureGroup(FrattiniSubgroup(h),CommutatorSubgroup(h,g));
    if Size(c)<=1 or not IsSubgroup(Center(g),c) or Exponent(c)>2 then continue; fi;
    for t in GeneratorsOfGroup(g) do
      for x in GeneratorsOfGroup(g) do
        if Comm(Comm(x,t),t)<>Comm(x,t^2)*Comm(x,t)^-2 then Error("power"); fi;
        n[6]:=n[6]+1;
      od;
    od;
    for d in MaximalSubgroups(g) do
      if Exponent(d/DerivedSubgroup(d))<4 then continue; fi;
      if not IsSubgroup(c,CommutatorSubgroup(FrattiniSubgroup(d),g)) then Error("commuting"); fi;
      n[7]:=n[7]+1;
    od;
  od;
  for i in [2,3] do
    g:=ElementaryAbelianGroup(2^(i+2));
    for h in MaximalSubgroups(g) do
      for c in MaximalSubgroups(h) do
        if Index(g,c)<>4 then Error("index"); fi;
        for t in MaximalSubgroups(g) do
          if t=h or not IsSubgroup(t,c) then continue; fi;
          if ClosureGroup(t,h)<>g or Intersection(t,h)<>c then Error("two normal lines"); fi;
          n[8]:=n[8]+1;
        od;
      od;
    od;
  od;
  Print("alternating, generation, inversion, row8, character, power, commuting, lines ",n,"\n");
  n:=[0,0,0];
  for a in mats do for i in v do for j in v do
    if i=j then continue; fi;
    for w in v do
      if RankMat(a)=2 and RankMat([i*a,w])=1 and RankMat([j*a,w])=1 then Error("outside"); fi;
      n[1]:=n[1]+1;
    od;
  od; od; od;
  for a in mats do for w in v do
    if RankMat(a)<>1 then continue; fi;
    # Common radical on basis d,e,f,x,y. The d row pairs
    # independently with x,y modulo the first two coordinates.
    for r in mats do
      z:=Filtered(Elements(k^5),q->
        IsZero(q[1]) and IsZero(q[4]) and IsZero(q[5]) and
        IsZero(q[2]*w) and IsZero(q[2]*r+q[3]*a));
      if Length(z)<>1 then Error("radical"); fi;
      n[2]:=n[2]+1;
    od;
  od; od;
  for a in mats do
    if RankMat(a)<=1 and Length(Filtered(v,x->IsZero(x*a)))=0 then Error("kernel"); fi;
    n[3]:=n[3]+1;
  od;
  Print("outside, radical, kernel ",n,"\n");
end;;
Long13();
Print("DONE long\n");
QUIT;

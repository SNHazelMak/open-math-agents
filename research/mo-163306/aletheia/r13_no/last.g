SizeScreen([4000,24]);;
Last13:=function()
  local k,h,f,u,y,d,e,m,z,t,r,n,p,q,s,l,i,j,a,b,g,v,x,mv,t0;
  n:=[0,0,0,0,0,0];
  y:=AbelianGroup(IsPcGroup,[8,2,2,2,2]);
  for d in AllSubgroups(y) do
    if Size(d)<>32 or not IsCyclic(y/d) then continue; fi;
    for t in Elements(y) do
      if t^2 in d then continue; fi;
      if Order(t)<>8 or t^4=One(y) then Error("fourth"); fi;
      n[1]:=n[1]+1;
    od;
  od;
  h:=AbelianGroup(IsPcGroup,[4,2,2]); s:=FrattiniSubgroup(h);
  for j in Filtered(AllSubgroups(h),x->Size(x)=2 and s<>x) do
    f:=Omega(h,2,1); if Index(f,ClosureGroup(j,s))<>2 then Error("fixed"); fi;
    n[2]:=n[2]+1;
  od;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  for l in v do for a in p do for b in p do
    if not ForAll(v,x->IsZero(x*l) or x*a=x*b) then continue; fi;
    if a<>b then Error("two directions"); fi;
    n[3]:=n[3]+1;
  od; od; od;
  for l in v do for a in v do
    for m in Cartesian(p,p) do
      if IsZero(m) or not ForAll(v,i->not IsZero(i*a) or IsZero((i*m)*l)) then continue; fi;
      if not IsZero(m*l) and Number(v,i->not IsZero(i*m*l))<>2 then Error("coset"); fi;
      n[4]:=n[4]+1;
    od;
  od; od;
  t0:=Runtime();
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); f:=DerivedSubgroup(g);
    if not IsAbelian(f) then continue; fi;
    for t in GeneratorsOfGroup(g) do for x in GeneratorsOfGroup(g) do
      u:=Comm(t^2,x);
      if Comm(u,t^2)=One(g) then
        if Comm(t^4,x)<>u^2 then Error("fourth shift"); fi;
        n[5]:=n[5]+1;
      fi;
      if Size(f)>1 and IsSubgroup(Center(g),CommutatorSubgroup(f,g)) and Exponent(f)<=4 then
        e:=Omega(Intersection(f,Center(g)),2,1);
        if Index(f,e)=2 and Size(CommutatorSubgroup(f,g))>1 then
          if not IsElementaryAbelian(CommutatorSubgroup(f,g)) then Error("line action"); fi;
          n[6]:=n[6]+1;
        fi;
      fi;
    od; od;
  od;
  Print("long t, fixed, two directions, coset, fourth shift, line action ",n,"\n");
end;;
Last13();
Print("DONE last\n");
QUIT;

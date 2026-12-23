SizeScreen([4000,24]);;
Projection13:=function()
  local k,v,p,a,b,u,w,h,d,y,z,s,n,e,t,q,j,g,i,f;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x)); n:=[0,0,0,0,0,0,0];
  for a in Tuples(p,3) do for b in Tuples(p,3) do
    u:=List([a,b],x->List(x,r->r[1]));
    if RankMat(u)<>2 then continue; fi;
    w:=[a,b,a+b];
    if Length(Set(w,RankMat))<>1 then continue; fi;
    if RankMat(a)=1 and RankMat(Concatenation(a,b))<>1 then Error("common line"); fi;
    for h in v do
      d:=List([a,b],x->x*h);
      if RankMat(d)<2 and (not IsZero(d) or RankMat(a)<>1) then Error("rank two form"); fi;
      n[1]:=n[1]+1;
    od;
  od; od;
  for a in Elements(k^3) do
    if IsZero(a) then continue; fi;
    u:=Zero(k);
    w:=[[u,a[1],a[2]],[a[1],u,a[3]],[a[2],a[3],u]]*One(k);
    for b in Tuples(p,3) do
      if RankMat(b)<>2 then continue; fi;
      if not ForAny(v,x->not IsZero(x*w{[1,2]}) and not IsZero(x*b{[1,2]})) then Error("intersection"); fi;
      n[2]:=n[2]+1;
    od;
  od;
  for y in [AbelianGroup([4,4,2,2,2]),AbelianGroup([8,2,2,2,2])] do
    s:=FrattiniSubgroup(y); e:=Omega(y,2,1);
    for z in AllSubgroups(y) do
      if Index(y,z)<>4 then continue; fi;
      if IsCyclic(y/z) and Exponent(y)=8 then
        if ClosureGroup(z,s)<>ClosureGroup(e,s) then Error("short hyperplane"); fi;
        n[3]:=n[3]+1;
      fi;
      if not IsSubgroup(z,s) or Exponent(y)<>8 then continue; fi;
      if Exponent(z)<=4 then
        for t in GeneratorsOfGroup(z) do
          for q in Elements(y) do
            if Order(q)=Order(t) and Order(q/t)>2 then Error("difference"); fi;
          od;
        od;
        n[4]:=n[4]+1;
      fi;
    od;
  od;
  h:=ElementaryAbelianGroup(16);
  for j in AllSubgroups(h) do
    if Size(j)<>4 then continue; fi;
    for e in MaximalSubgroups(h) do
      if not IsSubgroup(e,j) then continue; fi;
      if Number(MaximalSubgroups(h),x->IsSubgroup(x,j) and x<>e)<>2 then Error("functional"); fi;
      n[5]:=n[5]+1;
    od;
  od;
  for a in Elements(k^3) do
    if IsZero(a) then continue; fi;
    for b in Tuples(p,3) do
      if RankMat(b)<>2 then continue; fi;
      if not ForAny(v,x->RankMat([a,b*x])=2) then Error("common radical"); fi;
      n[6]:=n[6]+1;
    od;
  od;
  for i in [1..NumberSmallGroups(64)] do
    g:=SmallGroup(64,i);
    for u in Filtered(Elements(g),x->Order(x)=2) do
      for t in Elements(g) do
        a:=Comm(t,u); f:=Comm(a,t);
        if IsOne(f) or Comm(f,a)<>One(g) then continue; fi;
        if f^u<>f^-1 then Error("double inversion"); fi;
        n[7]:=n[7]+1;
      od;
    od;
  od;
  Print("mixed ranks, common direction, short hyperplanes, small exponent, odd line ",n,"\n");
end;;
Projection13();
Print("DONE projection\n");
QUIT;

SizeScreen([4000,24]);;
Row713:=function()
  local k,z,w,mat,g,m,c,r,n,a,b,s,x,y,p,q,v,js,f,i,j,h,t,u,d,e;
  k:=GF(2); z:=Zero(k); w:=One(k); n:=[0,0,0,0,0,0,0];
  for r in Elements(k^4) do
    a:=r[1]; b:=r[2]; c:=r[3]; s:=r[4];
    mat:=[[z,a,b,s,c],[a,z,s,z,z],[b,s,z,z,z],[s,z,z,z,z],[c,z,z,z,z]]*w;
    if RankMat(mat)=4 then
      if s=z or not IsZero([z,z,z,c,w]*mat) or RankMat(mat{[2..5]}{[2..5]})<>2 then Error("radical"); fi;
      n[1]:=n[1]+1;
    elif s<>z then Error("rank"); fi;
  od;
  p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  for x in v do for y in v do
    if x=y then continue; fi;
    for c in [z,w] do for i in [z,w] do for j in [z,w] do
      mat:=[[z,c,x[1],x[2],z],[c,z,y[1],y[2],z],[x[1],y[1],z,z,z],
            [x[2],y[2],z,z,z],[z,z,z,z,z]]*w;
      if RankMat(mat)<>4 or not IsZero([z,z,z,z,w]*mat) then Error("mixed"); fi;
      n[2]:=n[2]+1;
    od; od; od;
  od; od;
  for x in v do for y in p do
    if IsZero(y) then continue; fi;
    for c in p do
      if ForAll(v,j->not IsZero(c*j)) then Error("character"); fi;
      n[3]:=n[3]+1;
    od;
  od; od;
  for h in [AbelianGroup([4,2,2]),AbelianGroup([2,2,2,2])] do
    for j in Filtered(AllSubgroups(h),q->Size(q)=2) do
      for t in Filtered(AllSubgroups(h),q->Size(q)=2 and j<>q) do
        u:=ClosureGroup(j,t);
        if not IsElementaryAbelian(h/u) then continue; fi;
        for e in MaximalSubgroups(h) do
          if not IsSubgroup(e,u) then continue; fi;
          if Index(e,u)<>2 then Error("central line"); fi;
          n[4]:=n[4]+1;
        od;
      od;
    od;
  od;
  for h in [AbelianGroup([4,4,2,2,2]),AbelianGroup([8,2,2,2,2])] do
    for u in AllSubgroups(h) do
      if Size(u)<>32 or not IsElementaryAbelian(h/u) then continue; fi;
      for q in AllSubgroups(u) do
        if Size(q)<>8 or Exponent(q)<>4 or not IsElementaryAbelian(u/q) then continue; fi;
        if Size(FrattiniSubgroup(u))<=2 then continue; fi;
        if FrattiniSubgroup(u)<>FrattiniSubgroup(h) then Error("doubles"); fi;
        if Exponent(h)=4 and Size(Omega(q,2,1))<>4 then Error("short"); fi;
        n[5]:=n[5]+1;
      od;
    od;
  od;
  for h in [AbelianGroup([4,4,2]),AbelianGroup([4,2,2,2])] do
    for q in Filtered(AllSubgroups(h),x->Size(x)=8 and IsElementaryAbelian(x) and IsElementaryAbelian(h/x)) do
      if Exponent(h)=4 and Size(FrattiniSubgroup(h))=4 then
        if not ForAll(Elements(h),u->u in q or Order(u)=4) then Error("long lift"); fi;
        n[6]:=n[6]+1;
      fi;
    od;
  od;
  # Rank-one map into a fixed line, vanishing on the mixed image.
  for x in Filtered(Elements(k^3),x->not IsZero(x)) do
    for y in Filtered(Elements(k^3),y->not IsZero(y)) do
      if x<>y and Length(Filtered(Elements(k^3),u->IsZero(x*u) and IsZero(y*u)))<>2 then Error("annihilator"); fi;
      n[7]:=n[7]+1;
    od;
  od;
  Print("radical, mixed, character, centre line, doubles, long lift, annihilator ",n,"\n");
end;;
Row713();
Print("DONE row7\n");
QUIT;

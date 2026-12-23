SizeScreen([4000,24]);;
SmallJ13:=function()
  local k,p,v,u,h,a,b,d,e,c,m,y,x,z,t,j,i,g,r,l,q,cl,n,f,w,s,o,cs,el,idx,pr,rank,cyc;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x)); n:=[0,0,0,0,0,0,0,0];
  u:=IdentityMat(3,k);
  c:=Filtered(Elements(GL(3,2)),x->Order(x)<=2);
  for x in c do for y in c do
    if x*y<>y*x or (x=u and y=u) then continue; fi;
    d:=List([x,y,x*y],t->t-u);
    e:=Filtered(d,t->not IsZero(t));
    if Length(e)<3 or RankMat(Concatenation(List(e,t->NullspaceMat(t))))<3 then
      if not ForAll(e,t->NullspaceMat(t)*e[1]=0*t{[1,2]}) then Error("plane"); fi;
      n[1]:=n[1]+1;
    else
      if RankMat(Concatenation(e))<>1 or not IsZero(d[1]*d[2]) then Error("line"); fi;
      n[2]:=n[2]+1;
    fi;
  od; od;
  for m in Cartesian(p,p) do
    if not ForAll(v,x->IsZero(x*m*x)) then continue; fi;
    if not IsZero(m) and RankMat(m)<>2 then Error("alternating"); fi;
    n[3]:=n[3]+1;
  od;
  for s in v do for r in v do
    if s=r then continue; fi;
    for i in [1..3] do
      h:=[s,r,s+r][i];
      for a in p do
        if IsZero(a*h{[2,1]}) and RankMat([a,h])=2 then Error("rank two"); fi;
        n[4]:=n[4]+1;
      od;
    od;
  od; od;
  # Quotient types, images and doubles inside abelian Y of order 128.
  for t in [[4,4,2,2,2],[8,2,2,2,2],[4,4,4,2],[8,4,2,2],[16,2,2,2]] do
    y:=AbelianGroup(IsPcGroup,t); g:=FrattiniSubgroup(y); el:=Elements(y);
    for z in AllSubgroups(y) do
      if Size(z)<>32 or not IsCyclic(y/z) then continue; fi;
      o:=Omega(z,2,1); s:=Intersection(z,g);
      if Size(s)<>2^(6-Length(t)) then Error("projection"); fi;
      n[5]:=n[5]+1;
      for q in AllSubgroups(z) do
        if Size(q)<>8 or Exponent(q)>4 then continue; fi;
        pr:=h->Index(h,Intersection(g,h));
        if pr(q)=2 and Size(o)=8 and IsSubgroup(ClosureGroup(o,s),q) and
           Exponent(q)=4 and Exponent(z)<>8 then Error("invariant line"); fi;
        if Exponent(z)=8 and Exponent(ClosureGroup(o,s))>4 then Error("short preimage"); fi;
        n[6]:=n[6]+1;
        if IsElementaryAbelian(z/q) and IsSubgroup(q,s) then
          if pr(q)<>2^(Length(t)-3) then Error("dimension"); fi;
          n[7]:=n[7]+1;
        fi;
        if Length(t)=5 and not IsElementaryAbelian(q) and IsSubgroup(ClosureGroup(o,s),q) then Error("index two"); fi;
      od;
    od;
  od;
  y:=AbelianGroup(IsPcGroup,[8,2,2]);
  for x in Elements(y) do for z in Elements(y) do
    if Order(x)<=4 and Order(z)<=4 and Size(Group(x,z))>8 then Error("short image"); fi;
    n[8]:=n[8]+1;
  od; od;
  Print("fixed plane, common line, alternating, rank, kernels, Q, norm, short: ",n,"\n");
end;;
SmallJ13();
Print("DONE small J\n");
QUIT;

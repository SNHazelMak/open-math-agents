SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
o6eqLocal:=function(c)
  local a,s,u,x,h,i,j,k,z,l,d,f,v,res,e;
  if not IsAbelian(c) then return [0,0,0,0]; fi;
  s:=SylowSubgroup(AutomorphismGroup(c),2);
  d:=function(g,a) return Group(Concatenation([One(g)],List(GeneratorsOfGroup(g),v->v^-1*Image(a,v)))); end;
  f:=function(g,a) return Subgroup(g,Filtered(Elements(g),v->Image(a,v)=v)); end;
  res:=[0,0,0,0];
  for a in ConjugacyClasses(s) do
    h:=Representative(a);
    if Order(h)<>4 then continue; fi;
    for x in Elements(Centralizer(s,h)) do
      if Order(x)<>2 or x=h^2 or Size(d(c,x))<>4 then continue; fi;
      i:=f(c,x);
      z:=d(i,h);
      if Size(z)<>2 then continue; fi;
      e:=h^2;
      if Size(d(c,e))=4 then e:=e*x; fi;
      l:=d(c,e);
      j:=f(c,e);
      k:=d(j,x);
      Assert(0, Size(l)=2 and Size(k)=2 and (k=z or l=z));
      if IsCyclic(c/i) then
        Assert(0,l=z); res[1]:=res[1]+1;
      else
        res[2]:=res[2]+1;
      fi;
      if l=k then res[3]:=res[3]+1; else res[4]:=res[4]+1; fi;
    od;
  od;
  return res;
end;;
for n in [8,16,32] do
  Print("order ",n," [cyclic, elementary, same, distinct] ",
    Sum([1..NrSmallGroups(n)],j->o6eqLocal(SmallGroup(n,j))),"\n");
od;
o6eqHist:=function()
  local h,i,j,a,b,m,n,d,l,c,r;
  r:=0;
  for h in [1..6] do for i in [0..8] do for j in [0..8] do
    n:=[h,h,h,i,j];
    for l in [1..5] do for c in [1..5] do
      d:=ShallowCopy(n); d[3]:=d[3]-1; d[l]:=d[l]-1;
      if Minimum(d)<0 then continue; fi;
      m:=ShallowCopy(d); m[1]:=m[1]+1; m[c]:=m[c]+1;
      if SortedList(m)<>SortedList(n) then continue; fi;
      Assert(0,Number(m{[1..3]},a->a>0)>=2);
      Assert(0,ForAll([4,5],a->n[a]=0 or m[a]>0));
      r:=r+1;
    od; od;
  od; od; od;
  Print("admissible colour histograms with opposed increments: ",r,"\n");
end;;
o6eqHist();
o6eqEven:=function()
  local v,s,i,r,u,k,rows,y,restr,seen,z;
  v:=GF(2)^3;
  s:=Filtered(Elements(v),x->not IsZero(x));
  z:=Filtered(Elements(GF(2)^2),x->not IsZero(x));
  seen:=0;
  for i in [1..3] do
    for rows in Tuples(s,i) do
      if RankMat(rows)<>i then continue; fi;
      r:=TransposedMat(rows);
      u:=Length(Filtered(r,a->not IsZero(a)));
      restr:=List([1..3],k->List(r[k],a->a*z[k]));
      y:=Sum(restr);
      if RankMat(y)=i and ForAll(restr,m->IsZero(m) or m=y) then
        seen:=seen+1; Assert(0,u=1 and i=1);
      fi;
    od;
  od;
  Print("even section: admissible single-line restrictions ",seen,"\n");
end;;
o6eqEven();
o6eqCyclic:=function(h)
  local n,a,e,b,x,t,v,r,l,ks,w;
  n:=[0,0,0];
  if IsAbelian(h) then return n; fi;
  for a in NormalSubgroups(h) do
    if Index(h,a)<>4 or not IsCyclic(h/a) then continue; fi;
    e:=Centre(a); b:=Centre(h);
    if not IsSubset(e,b) or Index(e,b)<>4 then continue; fi;
    t:=First(h,w->not w^2 in a);
    x:=CommutatorSubgroup(e,Group(t));
    l:=CommutatorSubgroup(e,Group(t^2));
    ks:=Centralizer(e,t^2);
    Assert(0,Size(l)=2 and CommutatorSubgroup(ks,Group(t))=l);
    if IsElementaryAbelian(e/b) then
      Assert(0,IsElementaryAbelian(x) and CommutatorSubgroup(x,Group(t))=l);
      n[1]:=n[1]+1;
    else
      Assert(0,IsCyclic(x) and IsSubset(b,x));
      n[2]:=n[2]+1;
    fi;
    if not IsAbelian(a) then n[3]:=n[3]+1; fi;
  od;
  return n;
end;;
for n in [16,32,64] do
  Print("cyclic sections ",n," [elementary dual, cyclic dual, nonabelian base] ",
    Sum([1..NrSmallGroups(n)],j->o6eqCyclic(SmallGroup(n,j))),"\n");
od;
Print("nonabelian products: ",
  Sum([6,7],j->o6eqCyclic(DirectProduct(SmallGroup(32,j),SmallGroup(8,3)))),"\n");
QUIT;

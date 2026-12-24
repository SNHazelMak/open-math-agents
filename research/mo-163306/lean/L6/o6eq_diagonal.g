SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
o6diag:=function(c)
  local s,h,x,t,d,p,i,a,j,r,k,cls;
  if not IsAbelian(c) or Exponent(c)<>4 then return [0,0,0]; fi;
  s:=SylowSubgroup(AutomorphismGroup(c),2);
  d:=function(g,f) return g^-1*Image(f,g); end;
  r:=[0,0,0];
  for cls in ConjugacyClasses(s) do
    t:=Representative(cls);
    if Order(t)<>4 then continue; fi;
    i:=Subgroup(c,Filtered(Elements(c),g->Image(t,g)=g));
    if Index(c,i)<>4 or not IsCyclic(c/i) then continue; fi;
    a:=First(c,g->not g^2 in i);
    p:=d(a,t);
    Assert(0,Order(p)=4 and p in i and p^2=d(a^2,t));
    r[1]:=r[1]+1;
    for x in Elements(Centralizer(s,t)) do
      if Order(x)<>2 or not ForAll(Omega(c,2,1),g->Image(x,g)=g) then continue; fi;
      Assert(0,Image(x,p)=p or Image(x,p)=p^-1);
      if Image(x,p)=p^-1 then r[2]:=r[2]+1; fi;
      for k in Elements(c) do
        if k^2 in i or Image(x,k)<>k^-1 then continue; fi;
        Assert(0,Image(x,p)=p^-1);
        r[3]:=r[3]+1;
      od;
    od;
  od;
  return r;
end;;
for n in [16,32,64] do
  Print("diagonal ",n," [cyclic sections, inverted p, inverted generator tests] ",
     Sum([1..NrSmallGroups(n)],j->o6diag(SmallGroup(n,j))),"\n");
od;
o6squares:=function(c)
  local i,om,c2,i2,r;
  if not IsAbelian(c) or Exponent(c)=2 then return [0,0]; fi;
  om:=Omega(c,2,1); c2:=Agemo(c,2,1); r:=[0,0];
  for i in AllSubgroups(c) do
    if Index(c,i)<>4 or not IsSubset(i,c2) or IsSubset(i,om) then continue; fi;
    i2:=Agemo(i,2,1);
    Assert(0,Index(c2,i2)<=2);
    if Index(c2,i2)=2 then
      Assert(0,Index(om,Intersection(om,i))=2);
      r[1]:=r[1]+1;
      if not IsSubset(i2,Omega(c2,2,1)) then
        Assert(0,Agemo(c,2,2)=Agemo(i,2,2));
        r[2]:=r[2]+1;
      fi;
    fi;
  od;
  return r;
end;;
for n in [16,32,64] do
  Print("square tests ",n," [index two, fourth power] ",
    Sum([1..NrSmallGroups(n)],j->o6squares(SmallGroup(n,j))),"\n");
od;
QUIT;

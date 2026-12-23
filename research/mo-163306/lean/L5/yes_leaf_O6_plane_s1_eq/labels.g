# Local tests for the moving-bottom obstruction; run from research/mo-163306.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
o6labeltest:=function(h)
  local a,e,r,x,j,t,c,count,gs,events,u,alpha,l;
  count:=0; events:=0;
  if IsAbelian(h) or Size(DerivedSubgroup(h))<4 then return [0,0]; fi;
  for a in NormalSubgroups(h) do
    if Index(h,a)<>4 or not IsElementaryAbelian(h/a) then continue; fi;
    e:=Centre(a);
    if Size(e)<8 then continue; fi;
    gs:=Filtered(AsList(RightTransversal(h,a)),u->not u in a);
    for x in gs do
      t:=CommutatorSubgroup(e,Group(x));
      if not (Size(t)=4 and IsElementaryAbelian(t)) then continue; fi;
      for r in gs do
        if Index(e,Centralizer(e,r))<>2 then continue; fi;
        j:=Centralizer(e,r);
        if not IsSubset(j,Centralizer(e,x)) then continue; fi;
        l:=CommutatorSubgroup(j,Group(x));
        Assert(0,Size(l)=2 and IsSubset(t,l));
        count:=count+1;
        for alpha in GeneratorsOfGroup(AutomorphismGroup(h)) do
          if Image(alpha,a)=a and Image(alpha,x)/x in a and Image(alpha,r)/r in a
              and ForAny(t,u->Image(alpha,u)<>u) then
            Assert(0,Filtered(Elements(t),u->Image(alpha,u)=u)=Elements(l));
            events:=events+1;
          fi;
        od;
      od;
    od;
  od;
  return [count,events];
end;;
for o6order in [16,32,64] do
  Print(o6order," local edges, moving actions: ",
    Sum([1..NrSmallGroups(o6order)],i->o6labeltest(SmallGroup(o6order,i))),"\n");
od;
Read("lean/L5/yes_leaf_O6_plane_s1_eq/cand_3.g");;
o6check:=function()
  local l,p,g,a,x,e,t,c,z;
  l:=cand_3Mark(); p:=l[1]; g:=Pcgs(p); a:=Subgroup(p,g{[7..14]});
  x:=g[5]; e:=g[6]; t:=g[4]; c:=CommutatorSubgroup(a,Group(x));
  z:=CommutatorSubgroup(Centralizer(a,e),Group(x));
  Assert(0,Size(c)=4 and IsElementaryAbelian(c) and Index(a,Centralizer(a,e))=2
    and z=Centralizer(c,t) and z=Group(g[13]*g[14]));
  Print("crossed model: N outer label orders ",[Size(CommutatorSubgroup(a,Group(e))),Size(z)],
    ", fixed line z3 verified\n");
end;;
o6check();
o6full:=function(i)
  local p,g,a,x,e,t,first,second,third;
  Read(Concatenation("lean/L5/yes_leaf_O6_plane_s1_eq/cand_",String(i),".g"));
  p:=Candidate(); g:=Pcgs(p); a:=Subgroup(p,g{[7..14]});
  x:=g[4]; e:=g[6]; t:=g[5];
  first:=CommutatorSubgroup(a,Group(e));
  second:=CommutatorSubgroup(Centralizer(a,e),Group(x));
  third:=CommutatorSubgroup(Centralizer(a,Group(e,x)),Group(t));
  Assert(0,Size(first)=2 and Size(second)=2 and first=third);
  Print("full model ",i,": first=last, distinct N labels ",
    Length(Set([first,second,third])),", distinct M labels ",
    Length(Set(g{[1..3]},v->CommutatorSubgroup(a,Group(v)))),"\n");
end;;
o6full(6); o6full(7);
o6cyclic:=function(h)
  local a,e,t,b,d,count;
  count:=0;
  if IsAbelian(h) or Size(DerivedSubgroup(h))<4 then return 0; fi;
  for a in NormalSubgroups(h) do
    if Index(h,a)<>4 or not IsCyclic(h/a) then continue; fi;
    e:=Centre(a);
    t:=First(h,v->not v^2 in a);
    if Index(e,Centralizer(e,t))<>4 then continue; fi;
    b:=Centralizer(e,t^2);
    if Index(e,b)<>2 then continue; fi;
    d:=CommutatorSubgroup(e,Group(t^2));
    Assert(0,Size(d)=2 and d=CommutatorSubgroup(b,Group(t)));
    count:=count+1;
  od;
  return count;
end;;
for o6order in [16,32,64] do
  Print(o6order," matching cyclic sections: ",
    Sum([1..NrSmallGroups(o6order)],i->o6cyclic(SmallGroup(o6order,i))),"\n");
od;
QUIT;

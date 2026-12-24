SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
FullB:=function()
  local o,i,p,ab,c,b,t,k,q,u,y,v,l,z,h,g,a;
  a:=[0,0,0,0,0];
  for o in [16,32,64] do
    for i in [1..NumberSmallGroups(o)] do
      if o=64 and not i in [7,23,39] then continue; fi;
      p:=SmallGroup(o,i);
      if IsAbelian(p) then continue; fi;
      if Index(p,Centre(p))<=4 then
        if Size(DerivedSubgroup(p))>2 then Error("small central quotient"); fi;
        a[1]:=a[1]+1;
      fi;
      ab:=Filtered(NormalSubgroups(p),IsAbelian);
      for c in ab do
        for b in ab do
          u:=CommutatorSubgroup(c,b);
          if Size(u)=1 then continue; fi;
          for t in GeneratorsOfGroup(p) do
            k:=Subgroup(c,Filtered(Elements(c),g->ForAll(GeneratorsOfGroup(b),
              h->Comm(g,h)^t=Comm(g,h) and Comm(g^t,h)=Comm(g,h))));
            y:=Subgroup(b,List(GeneratorsOfGroup(b),h->Comm(h,t)));
            if Index(c,k)<=2 then
              if not IsSubgroup(Centralizer(c,y),k) then Error("cut"); fi;
              a[2]:=a[2]+1;
              if Index(c,k)=2 and not IsTrivial(y) then a[3]:=a[3]+1; fi;
            fi;
            if not IsSubgroup(Centralizer(p,c),y) then continue; fi;
            v:=CommutatorSubgroup(c,Group(t));
            l:=CommutatorSubgroup(u,Group(t));
            if CommutatorSubgroup(v,b)<>l then Error("transfer"); fi;
            a[4]:=a[4]+1;
            if not IsTrivial(l) then a[5]:=a[5]+1; fi;
          od;
        od;
      od;
    od;
  od;
  Print("full-row local checks: ",a,"\n");
end;;
FullB();;
UnitB:=function()
  local s,x,b,c,t,k,y,u,l,v;
  s:=function(i,j)
    local m;
    m:=IdentityMat(4,GF(2));
    m[i][j]:=One(GF(2));
    return m;
  end;
  b:=Group(s(1,4),s(2,4),s(3,4));
  c:=Group(s(1,2),s(1,3),s(1,4)); t:=s(2,3);
  k:=Subgroup(c,Filtered(Elements(c),g->ForAll(GeneratorsOfGroup(b),
        h->Comm(g,h)^t=Comm(g,h) and Comm(g^t,h)=Comm(g,h))));
  y:=Subgroup(b,List(GeneratorsOfGroup(b),h->Comm(h,t)));
  if Index(c,k)<>2 or Size(y)<>2 or Centralizer(c,y)<>k then Error("UT cut"); fi;
  c:=Group(s(1,3),s(1,4),s(2,3),s(2,4)); t:=s(1,2);
  u:=CommutatorSubgroup(c,b);
  v:=CommutatorSubgroup(c,Group(t));
  l:=CommutatorSubgroup(u,Group(t));
  y:=Subgroup(b,List(GeneratorsOfGroup(b),h->Comm(h,t)));
  if Centralizer(c,y)<>c or Size(l)<>2 or CommutatorSubgroup(v,b)<>l then Error("UT correction"); fi;
  Print("UT4 nontrivial cut and transfer passed\n");
end;;
UnitB();;
IndexTwoB:=function()
  local i,g,b,z,a,f,d,m,c;
  c:=[0,0];
  for i in [1..NumberSmallGroups(32)] do
    g:=SmallGroup(32,i);
    if IsAbelian(g) then continue; fi;
    z:=Centre(g);
    for b in NormalSubgroups(g) do
      if not IsAbelian(b) or not IsAbelian(FactorGroup(g,Centralizer(g,b))) then continue; fi;
      f:=Subgroup(g,Filtered(Elements(g),x->ForAll(GeneratorsOfGroup(b),y->Comm(y,x) in z)));
      if Index(g,f)<>2 then continue; fi;
      for a in Elements(g) do
        if ForAll(GeneratorsOfGroup(b),x->Comm(x,a)^2=One(g) and Comm(x,a^2)=One(g)) then
          c[1]:=c[1]+1;
          if not a in f then Error("central operator"); fi;
          if not a in Centralizer(g,b) then c[2]:=c[2]+1; fi;
        fi;
      od;
    od;
  od;
  Print("index-two operator tests: ",c,"\n");
end;;
IndexTwoB();;
QUIT;

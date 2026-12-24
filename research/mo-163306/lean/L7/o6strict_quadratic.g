SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Check7:=function(ok,tag)
  if not ok then Error(tag); fi;
end;;
Bit7:=b->Position([false,true],b)-1;;

# D and T are the two generating operator groups, B the abelian module.
Cross7:=function(g,b,d,t)
  local x,y,r,s,z;
  x:=CommutatorSubgroup(b,d); y:=CommutatorSubgroup(b,t);
  r:=CommutatorSubgroup(x,t); s:=CommutatorSubgroup(y,d);
  z:=ClosureGroup(r,s);
  Check7(IsSubgroup(z,CommutatorSubgroup(b,CommutatorSubgroup(d,t))),"mixed image");
  if IsSubgroup(Centralizer(g,b),CommutatorSubgroup(d,t)) then
    Check7(r=s,"commuting differences");
  fi;
  return [1,Bit7(Size(z)>1),Bit7(Size(CommutatorSubgroup(b,CommutatorSubgroup(d,t)))>1)];
end;;

Small7:=function()
  local o,id,g,ns,abs,b,d,t,c,k,m,a,r,s,u,v,i,l,y,z,n,ct,cr,ft;
  ct:=[0,0,0]; cr:=[0,0,0]; ft:=[0,0];
  for o in [16,32,64] do
    for id in [1..NumberSmallGroups(o)] do
      if o=64 and not id in [7,23,39,77,88,135,150,180,233,256] then continue; fi;
      g:=SmallGroup(o,id);
      if IsAbelian(g) then continue; fi;
      ns:=NormalSubgroups(g); abs:=Filtered(ns,IsAbelian);
      for b in abs do
        c:=Centralizer(g,b);
        if Index(g,c)<2 then continue; fi;
        for d in MaximalSubgroups(g) do
          if not IsSubgroup(d,c) or not IsAbelian(FactorGroup(d,c)) then continue; fi;
          i:=Centralizer(b,d);
          if not IsSubgroup(i,CommutatorSubgroup(b,d)) then continue; fi;
          for t in ns do
            if IsSubgroup(d,t) or not IsSubgroup(t,c) or not IsAbelian(FactorGroup(t,c)) then continue; fi;
            cr:=cr+Cross7(g,b,d,t);
            v:=Centralizer(b,t); u:=Intersection(i,v); l:=Intersection(d,t);
            Check7(u=Intersection(b,Centre(g)),"fixed meet");
            Check7(IsSubgroup(Centralizer(b,l),ClosureGroup(i,v)),"fixed product");
            if IsSubgroup(v,CommutatorSubgroup(b,t)) then
              Check7(IsSubgroup(u,CommutatorSubgroup(b,l)),"central intersection");
            fi;
            ct:=ct+[1,Bit7(i<>u),Bit7(Size(l)>Size(c))];
          od;
          for k in abs do
            if not IsSubgroup(b,k) or Index(b,k)<>2 then continue; fi;
            if not IsSubgroup(k,CommutatorSubgroup(b,g)) then continue; fi;
            if ClosureGroup(k,Intersection(b,Centre(g)))<>b then continue; fi;
            y:=Centralizer(k,d); z:=Centralizer(b,d);
            Check7(CommutatorSubgroup(k,d)=CommutatorSubgroup(b,d),"line action");
            Check7(CommutatorSubgroup(y,g)=CommutatorSubgroup(z,g),"fixed functor");
            Check7(Index(k,y)=Index(b,z),"line fixed index");
            ft:=ft+[1,Bit7(Size(CommutatorSubgroup(z,g))>1)];
          od;
        od;
      od;
    od;
  od;
  Print("fixed, mixed, line ",ct," ",cr," ",ft,"\n");
end;;
Small7();;

# UT4 has two quadratic operator directions with nonzero mixed image.
Unit7:=function()
  local tr,x,y,z,b,g,d,t;
  tr:=function(i,j)
    local e;
    e:=IdentityMat(4,GF(2)); e[i][j]:=One(GF(2)); return e;
  end;
  x:=tr(1,2); y:=tr(2,3); z:=tr(3,4);
  b:=Group(z,tr(2,4),tr(1,4)); g:=Group(x,y,z);
  d:=ClosureGroup(b,Group(x,tr(1,3))); t:=ClosureGroup(b,Group(y,tr(1,3)));
  Check7(Cross7(g,b,d,t)=[1,1,1],"UT4");
  Check7(Size(CommutatorSubgroup(Centralizer(b,t),g))=2,"UT4 fixed line");
  Print("UT4 mixed identity passed\n");
end;;
Unit7();;

Slope7:=function()
  local n,o,id,g,ns,b,c,ups,fix,sc,top,a,f,r,m,s,t,k,v;
  n:=[0,0,0,0,0,0];
  for o in [16,32,64] do
    for id in [1..NumberSmallGroups(o)] do
      if o=64 and id mod 11<>2 then continue; fi;
      g:=SmallGroup(o,id); if IsAbelian(g) then continue; fi;
      ns:=NormalSubgroups(g);
      for b in Filtered(ns,IsAbelian) do
        c:=Centralizer(g,b); if c=g then continue; fi;
        ups:=Filtered(ns,s->IsSubgroup(s,c));
        fix:=List(ups,s->Centralizer(b,s));
        for r in [[2,1],[3,2],[4,3]] do
          sc:=List([1..Length(ups)],i->Index(ups[i],c)^r[1]*Size(fix[i])^r[2]);
          m:=Maximum(sc); top:=ups[Position(sc,m)];
          for a in [1..Length(ups)] do
            if sc[a]=m then top:=ClosureGroup(top,ups[a]); fi;
          od;
          Check7(sc[Position(ups,top)]=m,"slope join");
          n[1]:=n[1]+1;
          if top<>c and top<>g then n[2]:=n[2]+1; fi;
          if Number(sc,x->x=m)>1 then n[3]:=n[3]+1; fi;
          if ForAll([1..Length(ups)],i->ups[i]=c or Index(b,fix[i])>=2*Index(ups[i],c)) then
            for a in [1..Length(ups)] do
              if Index(b,fix[a])=2*Index(ups[a],c) and sc[a]>=sc[Position(ups,c)] then
                Check7(IsSubgroup(top,ups[a]),"slope absorbs tight");
                n[4]:=n[4]+1;
              fi;
            od;
          fi;
        od;
        for s in ups do
          for t in MaximalSubgroups(g) do
            if not IsSubgroup(t,c) or IsSubgroup(t,s) then continue; fi;
            a:=Intersection(s,t);
            f:=Centralizer(b,s); v:=Centralizer(b,a);
            Check7(Index(v,f)>=Index(Centralizer(b,t),Intersection(b,Centre(g))),"fixed space restriction");
            n[5]:=n[5]+1;
          od;
        od;
        for k in MaximalSubgroups(g) do
          if not IsSubgroup(k,c) then continue; fi;
          for s in MaximalSubgroups(g) do
            if s=k or not IsSubgroup(s,c) or not IsAbelian(FactorGroup(s,c)) then continue; fi;
            Check7(ClosureGroup(c,CommutatorSubgroup(s,k))=ClosureGroup(c,DerivedSubgroup(g)),
              "cyclic complement derived");
            n[6]:=n[6]+1;
          od;
        od;
      od;
    od;
  od;
  Print("slope and restriction ",n,"\n");
end;;
Slope7();;

# Two complementary normal operator groups: compare their fixed groups
# and the paired power/commutator terms on the abelian module.
Split7:=function()
  local o,i,g,b,c,ns,d,t,u,v,f,h,k,n,x,y,r;
  n:=[0,0,0];
  for o in [16,32,64] do
    for i in [1..NumberSmallGroups(o)] do
      if o=64 and i mod 11<>2 then continue; fi;
      g:=SmallGroup(o,i); ns:=NormalSubgroups(g);
      for b in Filtered(ns,IsAbelian) do
        c:=Centralizer(g,b); if Index(g,c)<4 then continue; fi;
        h:=Filtered(ns,x->x<>c and x<>g and IsSubgroup(x,c));
        for d in h do
          for t in h do
            if Intersection(d,t)<>c or ClosureGroup(d,t)<>g then continue; fi;
            u:=Centralizer(b,d); v:=Centralizer(b,t);
            if ClosureGroup(u,v)<>b then continue; fi;
            f:=Intersection(b,Centre(g));
            Check7(Intersection(u,v)=f,"complement fixed intersection");
            x:=CommutatorSubgroup(b,d); y:=CommutatorSubgroup(b,t);
            Check7(IsSubgroup(v,x) and IsSubgroup(u,y),"complementary images");
            k:=ClosureGroup(ClosureGroup(FrattiniSubgroup(b),x),y);
            r:=ClosureGroup(ClosureGroup(FrattiniSubgroup(v),x),f);
            Check7(Index(ClosureGroup(k,f),f)=Index(r,f)*
              Index(ClosureGroup(ClosureGroup(FrattiniSubgroup(u),y),f),f),"factor bound");
            n:=n+[1,Bit7(not IsSubgroup(f,k)),Bit7(not IsTrivial(FrattiniSubgroup(b)))];
          od;
        od;
      od;
    od;
  od;
  Print("complementary actions ",n,"\n");
end;;
Split7();;
QUIT;

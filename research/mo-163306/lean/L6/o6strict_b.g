SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
CheckB:=function(p,msg)
  if not p then Error(msg); fi;
end;;
ZtwoB:=function(g)
  return UpperCentralSeriesOfGroup(g)[Maximum(1,Length(UpperCentralSeriesOfGroup(g))-2)];
end;;
ScreenB:=function()
  local o,i,g,d,z,a,s,k,j,t,h,q,x,g2,n,l,r,w,counts,ids;
  counts:=[0,0,0,0,0,0,0,0];
  for o in [16,32,64] do
    ids:=[1..NumberSmallGroups(o)];
    for i in ids do
      g:=SmallGroup(o,i);
      if IsAbelian(g) then continue; fi;
      z:=Centre(g); g2:=ZtwoB(g);
      if Exponent(z)<>2 then continue; fi;
      if NilpotencyClassOfGroup(g)<=3 then
        counts[1]:=counts[1]+1;
        CheckB(IsSubgroup(g2,FrattiniSubgroup(g)),"class-three Frattini");
        CheckB(IsSubgroup(Centre(g2),FrattiniSubgroup(g)),"Frattini centralizes second centre");
      fi;
      for d in MaximalSubgroups(g) do
        if not IsSubgroup(d,z) then continue; fi;
        if IsSubgroup(d,g2) then continue; fi;
        l:=Intersection(d,g2);
        if IsSubgroup(Centre(g2),Centre(l)) then
          counts[2]:=counts[2]+1;
          CheckB(Size(Centre(g2))=2*Size(Centre(l)) or Size(Centre(g2))=Size(Centre(l)),"central index");
        else
          counts[3]:=counts[3]+1;
          CheckB(Size(Centre(g2))*2<=Size(Centre(l)),"moving central element");
        fi;
      od;
      for d in NormalSubgroups(g) do
        if Index(g,d)<>4 or not IsCyclic(FactorGroup(g,d)) or not IsSubgroup(d,z) then continue; fi;
        counts[4]:=counts[4]+1;
        t:=First(Elements(g),x->not x^2 in d);
        a:=FrattiniSubgroup(d);
        s:=ClosureGroup(a,z);
        if not IsSubgroup(s,DerivedSubgroup(g)) then continue; fi;
        counts[5]:=counts[5]+1;
        h:=Subgroup(d,Filtered(Elements(d),x->ForAll(GeneratorsOfGroup(d),r->Comm(x,r) in z)));
        for x in Elements(h) do
          CheckB(Comm(x,t) in Centre(d),"extension centralizes D");
          if Comm(x,t)<>One(g) then counts[6]:=counts[6]+1; fi;
        od;
        if not IsSubgroup(z,Intersection(Centre(d),a)) then continue; fi;
        counts[7]:=counts[7]+1;
        CheckB(Intersection(g2,d)=h,"D cut of second centre");
        if NilpotencyClassOfGroup(g)<=3 then
          counts[8]:=counts[8]+1;
          CheckB(g2=ClosureGroup(h,t^2) and Size(Centre(g2))=2*Size(Centre(h)),"central square");
        fi;
      od;
    od;
  od;
  Print("second-centre tests: ",counts,"\n");
end;;
ScreenB();;
PlaneB:=function()
  local base,g,ac,s,t,inv,r,d,y,w,a,j,g2,p,k,z,x,l;
  # C8^2 with commuting inversion and transvection; the latter also
  # acts on the elementary summand. This tests the cyclic side alone.
  base:=AbelianGroup([8,8,2,2]);
  g:=GeneratorsOfGroup(base);
  inv:=GroupHomomorphismByImages(base,base,g,List(g,x->x^-1));
  r:=GroupHomomorphismByImages(base,base,g,[g[1]*g[2]^2,g[2],g[3]*g[4],g[4]]);
  ac:=Group(inv,r);
  p:=SemidirectProduct(ac,base);
  t:=Image(Embedding(p,1),r);
  s:=Image(Embedding(p,1),inv);
  d:=ClosureGroup(Image(Embedding(p,2)),s);
  a:=FrattiniSubgroup(d); w:=Centre(p);
  CheckB(IsSubgroup(d,w) and Exponent(w)=2 and Exponent(Centre(d))=2,"elementary centres");
  CheckB(IsSubgroup(w,Intersection(a,Centre(d))) and
         IsSubgroup(ClosureGroup(a,w),DerivedSubgroup(p)),"central cut");
  j:=Subgroup(d,Filtered(Elements(d),x->ForAll(GeneratorsOfGroup(d),y->Comm(x,y) in w)));
  g2:=ZtwoB(p);
  CheckB(Intersection(g2,d)=j and g2=ClosureGroup(j,t^2),"cyclic cut");
  CheckB(Size(Centre(g2))=2*Size(Centre(j)) and not IsSubgroup(Centralizer(d,t),j),"cyclic enlargement");
  Print("cyclic control [order, class, |J|, |Z(J)|, |Z(Z2)|]: ",
        [Size(p),NilpotencyClassOfGroup(p),Size(j),Size(Centre(j)),Size(Centre(g2))],"\n");
end;;
PlaneB();;
BottomB:=function(g)
  local a,k,s,m,top;
  s:=List(ConjugacyClassesSubgroups(g),Representative);
  a:=List(s,x->Size(x)*Size(Centralizer(g,x)));
  m:=Maximum(a);
  top:=First(s,x->a[Position(s,x)]=m and Size(x)=Maximum(List(Filtered(s,y->a[Position(s,y)]=m),Size)));
  return Centralizer(g,top);
end;;
ActionB:=function(g,k)
  local h,z,l,v;
  h:=Centralizer(g,k); z:=Centre(g);
  l:=Subgroup(g,Filtered(Elements(g),x->ForAll(GeneratorsOfGroup(g),r->Comm(x,r) in h)
            and ForAll(GeneratorsOfGroup(k),r->Comm(r,x) in z)));
  v:=Centralizer(k,l);
  return [h,l,v,CommutatorSubgroup(v,g)];
end;;
ActionScreenB:=function()
  local n,i,g,k,h,d,w,b,r,yn,yg,p,m,counts,t,a,x,s;
  counts:=[0,0,0,0,0,0];
  for n in [16,32,64] do
    for i in [1..NumberSmallGroups(n)] do
      if n=64 and i mod 7<>0 then continue; fi;
      g:=SmallGroup(n,i);
      if IsAbelian(g) or Exponent(Centre(g))<>2 then continue; fi;
      k:=BottomB(g); yg:=ActionB(g,k);
      counts[1]:=counts[1]+1;
      CheckB(IsSubgroup(yg[3],CommutatorSubgroup(k,g)) and
             IsSubgroup(yg[3],FrattiniSubgroup(k)),"central fixed layer");
      if Size(yg[4])>1 then counts[2]:=counts[2]+1; fi;
      for d in MaximalSubgroups(g) do
        w:=Centre(d); b:=BottomB(d);
        if not IsSubgroup(d,k) or not IsSubgroup(b,k) or ClosureGroup(k,w)<>b then continue; fi;
        yn:=ActionB(d,b);
        if ClosureGroup(d,yg[1])<>g or Intersection(d,yg[1])<>yn[1] then continue; fi;
        if Intersection(w,k)<>Centre(g) then continue; fi;
        counts[3]:=counts[3]+1;
        if k<>b then counts[4]:=counts[4]+1; fi;
        CheckB(Intersection(yg[2],d)=yn[2] and Intersection(yn[3],k)=yg[3] and
               yn[4]=yg[4],"intrinsic line layer");
      od;
      for b in NormalSubgroups(g) do
        if not IsAbelian(b) or not IsAbelian(FactorGroup(g,b)) then continue; fi;
        for t in Filtered(Elements(g),x->x^2 in b) do
          for x in GeneratorsOfGroup(g) do
            r:=Comm(t,x);
            counts[5]:=counts[5]+1;
            if Comm(t^2,x)<>One(g) then counts[6]:=counts[6]+1; fi;
            CheckB(Comm(t^2,x)=r^2*Comm(r,t),"action square correction");
          od;
        od;
      od;
    od;
  od;
  Print("bottom action tests: ",counts,"\n");
end;;
ActionScreenB();;
QUIT;

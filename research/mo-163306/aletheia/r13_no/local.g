SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Local13:=function()
  local t0,n,ord,i,p,h,k,a,c,u,v,f,s,z,b,d,x,g,m,j,t,y,e,r,phi,xx,hh,l;
  t0:=Runtime(); n:=List([1..14],i->0); phi:=FrattiniSubgroup;
  for ord in [16,32,64,128,256] do
    for i in [1..Minimum(1500,NrSmallGroups(ord))] do
      if Runtime()-t0>145000 then break; fi;
      p:=SmallGroup(ord,i); h:=DerivedSubgroup(p); k:=ClosureGroup(CommutatorSubgroup(h,p),phi(h));
      a:=phi(p); n[1]:=n[1]+1;
      if Size(h)>1 and IsAbelian(h) and IsSubgroup(Center(p),k) and Exponent(k)<=2 then
        n[2]:=n[2]+1;
        if Size(CommutatorSubgroup(h,a))<>1 then Error("central action"); fi;
        c:=Omega(Centralizer(h,p),2,1);
        if Index(h,c)=2 then
          f:=First(Elements(h),x->not x in c);
          for u in GeneratorsOfGroup(p) do for v in GeneratorsOfGroup(p) do
            if Comm(u^2,v)<>Comm(u,v)^2*Comm(Comm(u,v),u) then Error("square"); fi;
            if not Comm(u,v) in c and Comm(u^2,v)=One(p) and Comm(f,u)<>f^2 then Error("index two"); fi;
            n[3]:=n[3]+1;
          od; od;
        fi;
      fi;
      if Size(h)>1 and IsAbelian(h) and Size(CommutatorSubgroup(k,p))=2 and
         Index(k,Intersection(k,Center(p)))=2 then
        c:=Centralizer(p,k);
        if Index(p,c)<>2 then Error("character"); fi;
        for u in GeneratorsOfGroup(p) do
          if not u in c and IsSubgroup(Center(p),CommutatorSubgroup(h,Group(u))) then Error("symmetry"); fi;
          n[4]:=n[4]+1;
        od;
      fi;
      for m in MaximalSubgroups(p) do
        h:=DerivedSubgroup(m); if Size(h)=1 then continue; fi;
        f:=DerivedSubgroup(p); k:=ClosureGroup(CommutatorSubgroup(h,m),phi(h));
        g:=First(Elements(p),u->not u in m and Order(u)=2);
        if g=fail then continue; fi;
        if ClosureGroup(CommutatorSubgroup(f,p),phi(f))<>ClosureGroup(CommutatorSubgroup(f,m),phi(f)) then Error("split layer"); fi;
        n[5]:=n[5]+1;
        for x in GeneratorsOfGroup(m) do
          t:=Comm(x,g);
          if t^g<>t^-1 then Error("inversion"); fi;
          if not Comm(x^2,g)*t^-2 in CommutatorSubgroup(f,m) then Error("square inversion"); fi;
          n[6]:=n[6]+1;
        od;
        for d in MaximalSubgroups(m) do
          if not IsNormal(p,d) then continue; fi;
          t:=First(Elements(m),u->not u in d);
          j:=Intersection(h,DerivedSubgroup(ClosureGroup(d,g)));
          if Size(j)=1 then continue; fi;
          n[7]:=n[7]+1;
          for x in GeneratorsOfGroup(d) do
            u:=Comm(x,t); v:=Comm(x,g); y:=Comm(t,g);
            if IsAbelian(f) then
              if Comm(u,g)<>Comm(x,y)*Comm(v,t) then Error("cross"); fi;
              n[8]:=n[8]+1;
            fi;
            if IsSubgroup(Center(p),CommutatorSubgroup(h,d)) and IsAbelian(h) then
              if Comm(Comm(u,t),x)<>One(p) then Error("cyclic layer"); fi;
              n[9]:=n[9]+1;
            fi;
            if IsSubgroup(Center(p),CommutatorSubgroup(h,p)) then
              if Comm(u,v)<>One(p) then Error("central kills derived"); fi;
              n[10]:=n[10]+1;
            fi;
            if IsSubgroup(Center(p),j) and Exponent(j)<=2 and Comm(x,t) in j then
              if Comm(x,t^2)<>One(p) then Error("central squares"); fi;
              n[11]:=n[11]+1;
            fi;
          od;
        od;
      od;
      if Size(DerivedSubgroup(p))>1 then
        h:=DerivedSubgroup(p); z:=Center(p);
        for u in GeneratorsOfGroup(p) do for v in GeneratorsOfGroup(p) do
          f:=Comm(u,v); e:=Comm(f,u);
          if e in z and Order(e)<=2 and Order(f)<=4 then
            if Comm(u^4,v)<>One(p) then Error("fourth"); fi;
            n[12]:=n[12]+1;
          fi;
          if IsAbelian(h) and f^2 in z then
            if Comm(f,u)^2<>One(p) then Error("commutator square"); fi;
            n[13]:=n[13]+1;
          fi;
          if Size(CommutatorSubgroup(h,p))>1 and IsAbelian(h) and
             IsSubgroup(z,CommutatorSubgroup(CommutatorSubgroup(h,p),p)) then
            for x in GeneratorsOfGroup(h) do
              if Comm(Comm(x,u),v)<>Comm(Comm(x,v),u) then Error("module symmetry"); fi;
              n[14]:=n[14]+1;
            od;
          fi;
        od; od;
      fi;
    od;
    Print(ord,": ",n,"\n");
  od;
  Print("ms=",Runtime()-t0,"\n");
end;;
Local13();
Print("DONE local\n");
QUIT;

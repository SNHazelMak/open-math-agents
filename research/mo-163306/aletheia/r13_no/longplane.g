SizeScreen([4000,24]);;
LongPlane13:=function()
  local k,p,v,a,b,w,n,m,h,g,i,d,r,u,x,z,l,A,B;
  k:=GF(2); p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  n:=[0,0,0,0];
  for a in Tuples(p,2) do for b in Tuples(p,2) do
    w:=[a,b,a+b];
    if ForAny(w,IsZero) or RankMat(Concatenation(a,b))<>2 then continue; fi;
    for m in Tuples(p,2) do
      if IsZero(m) then continue; fi;
      if not ForAll([1,2,3],i->IsZero(w[i]*(v[i]*m))) then continue; fi;
      if RankMat(m)<>2 or ForAny(w,t->RankMat(t)<>1) then Error("dual ranks"); fi;
      if RankMat(List(w,t->First(v,x->IsZero(x*t))))<>1 then Error("kernel"); fi;
      n[1]:=n[1]+1;
    od;
    for m in v do
      for l in v do
        if not ForAny(v,x->not IsZero(x*m) and
            not IsZero((x[1]*a+x[2]*b)*l)) then Error("cyclic displacement"); fi;
        n[2]:=n[2]+1;
      od;
    od;
  od; od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); h:=DerivedSubgroup(g);
    for u in Filtered(Elements(g),x->Order(x)=2) do
      for r in Filtered(Elements(g),x->Order(x)=2) do
        m:=u*r;
        if not m^2 in Center(g) then continue; fi;
        for d in GeneratorsOfGroup(g) do
          if not Comm(d,r) in Center(g) then continue; fi;
          if Comm(Comm(d,m),r)<>One(g) then Error("central shifted commutator"); fi;
          n[4]:=n[4]+1;
        od;
      od;
    od;
    if not IsElementaryAbelian(h) then continue; fi;
    r:=CommutatorSubgroup(h,g);
    if IsTrivial(r) or not IsSubgroup(Center(g),r) then continue; fi;
    for d in MaximalSubgroups(g) do
      if not IsTrivial(CommutatorSubgroup(h,d)) then continue; fi;
      for u in Difference(Elements(g),Elements(d)) do
        if Set(Elements(h),x->Comm(x,u))<>Set(Elements(r)) then Error("cyclic image"); fi;
        n[3]:=n[3]+1;
      od;
    od;
  od;
  Print("dual ranks, cyclic spans, cyclic images, shifted checks ",n,"\nDONE longplane\n");
end;;
LongPlane13();
QUIT;

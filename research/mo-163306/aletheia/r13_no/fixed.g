SizeScreen([4000,24]);;
Fixed13:=function()
  local n,k,e,z,o,r,p,q,y,s,t,u,b,v,a,d,h,w,g,x,j,c,l,f,phi,grp,m,
        mat,basis,zero,one,i,kind,reg,co,keep,U0,A0,im,D0,O0,rad,ids;
  n:=List([1..9],i->0); k:=GF(2); zero:=Zero(k); one:=One(k);
  phi:=FrattiniSubgroup;
  for kind in [[8,2,2,2,2],[4,4,2,2,2]] do
    y:=AbelianGroup(kind); b:=phi(y); o:=Omega(y,2,1);
    for z in AllSubgroups(y) do
      if Size(z)<>32 then continue; fi;
      if IsCyclic(y/z) and AbelianInvariants(z)=[2,2,2,4] and Intersection(b,z)=phi(z) then
        if Exponent(y)=8 then
          for t in Filtered(Elements(y),x->not x^2 in z) do
            if Order(t)<>8 or not t^4 in phi(z) then Error("cyclic"); fi;
          od;
          if ClosureGroup(o,b)<>ClosureGroup(z,b) then Error("short hyperplane"); fi;
        else
          if ClosureGroup(o,b)<>ClosureGroup(Omega(z,2,1),b) then Error("short plane"); fi;
        fi;
        n[1]:=n[1]+1;
      fi;
      if not IsElementaryAbelian(y/z) then continue; fi;
      for l in Filtered(AllSubgroups(b),x->Size(x)=2) do
        if ClosureGroup(l,phi(z))<>b then continue; fi;
        if Size(ClosureGroup(o,z))=32 then Error("no projection"); fi;
        if Exponent(y)=8 and (Exponent(z)<>8 or ClosureGroup(o,z)<>y) then Error("projection"); fi;
        n[2]:=n[2]+1;
      od;
    od;
  od;
  # A vector-valued alternating map on E with fixed offset line h.
  # Test the two possible positions of the a,b plane relative to the common kernel.
  for reg in [0,1] do
    for i in [0,1] do for j in [0,1] do
      mat:=NullMat(5,5,k);
      if reg=1 then mat[1][2]:=i*one; else mat[1][3]:=i*one; mat[2][4]:=i*one; fi;
      mat[3][4]:=j*one; mat:=mat+TransposedMat(mat);
      if i=0 and RankMat(mat)>2 then Error("rank"); fi;
      if i<>0 then
        for l in Filtered(Elements(k^2),v->not IsZero(v)) do
          v:=[zero,zero,l[1],l[2],zero]*one;
          if reg=0 and IsZero(v*mat{[1..5]}{[1,2]}) then Error("mixed"); fi;
          n[3]:=n[3]+1;
        od;
      fi;
      if reg=0 and i=0 and j=1 then
        if RankMat(mat)<>2 or Length(NullspaceMat(mat))<>3 then Error("radical"); fi;
        n[4]:=n[4]+1;
      fi;
    od; od;
  od;
  for i in [2,3] do
    p:=Elements(k^i);
    for a in p do for b in p do
      if RankMat([a,b])>1 then continue; fi;
      if ForAll([a,b,a+b],x->not IsZero(x)) then Error("zero line"); fi;
      n[5]:=n[5]+1;
    od; od;
  od;
  # A nonzero square - difference comparison and the shifted q on h.
  for i in [3..5] do
    e:=Elements(k^i); p:=Filtered(e,x->not IsZero(x));
    for a in p do for b in p do
      if a=b then continue; fi;
      for c in e do
        if RankMat([a,c])=1 and RankMat([b,c])=1 and not IsZero(c) then Error("fixed"); fi;
        if ForAll(Filtered(e,x->IsZero(c*x)),v->IsZero(a*v) and IsZero(b*v)) then Error("two functions"); fi;
        n[6]:=n[6]+1;
      od;
    od; od;
  od;
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); h:=DerivedSubgroup(g); m:=ClosureGroup(phi(h),CommutatorSubgroup(h,g));
    if not IsAbelian(h) then continue; fi;
    for d in MaximalSubgroups(g) do
      if Size(DerivedSubgroup(d))>1 then
        if not IsSubgroup(m,CommutatorSubgroup(DerivedSubgroup(d),g)) then Error("image"); fi;
        n[7]:=n[7]+1;
      fi;
      for t in GeneratorsOfGroup(g) do
        if not IsSubgroup(m,CommutatorSubgroup(h,Group(t^2))) then Error("even"); fi;
        n[8]:=n[8]+1;
      od;
      if IsElementaryAbelian(h) and IsSubgroup(Center(g),h) then
        if not IsSubgroup(Center(g),phi(d)) then Error("square"); fi;
        n[9]:=n[9]+1;
      fi;
    od;
  od;
  Print("short, long, mixed, radical, zero, offsets, image, even, square ",n,"\n");
end;;
Fixed13();
Print("DONE fixed\n");
QUIT;

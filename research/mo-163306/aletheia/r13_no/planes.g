SizeScreen([4000,24]);;
PlaneTests:=function()
  local k,p,v,j,h,g,a,b,c,one,zero,q,l,f,x,y,r,w,u,t,d,i,s,n,e,z,o,
        F0,T0,J0,H0,K0,A0,B0,D1,D2,U0,W0,phi;
  n:=List([1..9],i->0); phi:=FrattiniSubgroup;
  k:=GF(2); one:=One(k); zero:=Zero(k);
  # A commuting elementary action on elementary H generating a moving plane.
  for g in [3,4] do
    h:=SylowSubgroup(GL(g,2),2);
    for a in Elements(h) do for b in Elements(h) do
      if a*b<>b*a then continue; fi;
      x:=a-One(h); y:=b-One(h);
      if RankMat(Concatenation(x,y))<>2 or IsZero(x*y) and IsZero(x*x) and IsZero(y*y) then continue; fi;
      if IsZero(x*x) and IsZero(y*y) then Error("symmetric"); fi;
      n[1]:=n[1]+1;
    od; od;
  od;
  for g in Filtered(AllSmallGroups(Size,32,IsAbelian,true),v->Size(phi(v))=4 and Exponent(v)=4) do
    K0:=phi(g); B0:=Omega(g,2,1);
    for j in MaximalSubgroups(g) do
      if Size(phi(j))<>2 then continue; fi;
      if not IsSubgroup(j,B0) then Error("torsion"); fi;
      for x in Elements(g) do
        if (x^2 in phi(j))<>(x in j) then Error("outside square"); fi;
        if x in j and (x in B0)<>(x^2=One(g)) then Error("inside square"); fi;
        n[2]:=n[2]+1;
      od;
    od;
  od;
  # The two-difference commutator table on J/K. D1=0, D2 transvection.
  p:=Elements(k^2); v:=Filtered(p,x->not IsZero(x));
  for a in Elements(GL(2,2)) do
    if Order(a)<>2 then continue; fi;
    D2:=a-One(a);
    for s in p do for w in p do for u in p do
      if w<>u or w*D2<>s or u*D2<>s then continue; fi;
      if not IsZero(s) and IsZero(u*D2) then Error("moved k"); fi;
      n[3]:=n[3]+1;
    od; od; od;
  od;
  # Three covering planes, one lifted layer of order two.
  g:=ElementaryAbelianGroup(32);
  K0:=Group(g.1,g.2); H0:=Group(g.1,g.3); B0:=ClosureGroup(K0,H0); T0:=Group(g.1);
  p:=Filtered(MaximalSubgroups(g),x->IsSubgroup(x,B0));
  for j in p do
    if Size(j)<>16 or not IsSubgroup(j,T0) then Error("plane"); fi;
    for a in Elements(j) do for b in Elements(g) do
      if a in B0 or b in j then continue; fi;
      if Length(Set([ClosureGroup(B0,a),ClosureGroup(B0,b),ClosureGroup(B0,a*b)]))<>3 then Error("lifts"); fi;
      n[4]:=n[4]+1;
    od; od;
  od;
  for a in v do for b in v do
    if a=b then continue; fi;
    for l in v do
      if Number([a,b,a+b],x->not IsZero(x*l))<>2 then Error("odd"); fi;
      n[5]:=n[5]+1;
    od;
  od; od;
  for x in Tuples([0,1],3) do for y in Tuples([0,1],3) do
    if Sum(x)<>2 or Sum(y)<>2 then continue; fi;
    if not ForAny([1..3],i->x[i]=1 and y[i]=1) then Error("overlap"); fi;
    n[6]:=n[6]+1;
  od; od;
  # Class-three commutator calculations and central square checks on small models.
  for i in [1..NrSmallGroups(64)] do
    g:=SmallGroup(64,i); f:=DerivedSubgroup(g); c:=CommutatorSubgroup(f,g);
    if Size(f)=1 or not IsAbelian(f) then continue; fi;
    if IsSubgroup(Center(g),c) and Exponent(c)<=2 then
      if Size(CommutatorSubgroup(f,phi(g)))>1 then Error("action"); fi;
      for x in GeneratorsOfGroup(g) do for y in GeneratorsOfGroup(g) do
        if Comm(x^2,y)<>Comm(x,y)^2*Comm(Comm(x,y),x) then Error("triple"); fi;
        n[7]:=n[7]+1;
      od; od;
      for x in Elements(g) do
        if phi(ClosureGroup(f,x^2))<>ClosureGroup(phi(f),x^4) then Error("double"); fi;
        n[8]:=n[8]+1;
      od;
    fi;
    for h in MaximalSubgroups(g) do
      if not IsAbelian(h) then continue; fi;
      x:=First(Elements(g),z->not z in h);
      if Order(x^2)>1 and not x^2 in Center(g) then Error("cyclic action"); fi;
      n[9]:=n[9]+1;
    od;
  od;
  Print("moving, torsion, table, lifts, odd, overlap, triple, double, cyclic ",n,"\n");
end;;
PlaneTests();
Print("DONE planes\n");
QUIT;

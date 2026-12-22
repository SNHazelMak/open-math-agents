SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
LoadPackage("autpgrp");;

R2Control := function(N0,Q0,central)
  local N, x, y, Q, z, pi, P, a, as, bs, b, m, S, q2, cyc;
  P := DirectProduct(N0,Q0);
  N := Image(Embedding(P,1)); Q := Image(Embedding(P,2));
  x := MinimalGeneratingSet(Q)[1]; y := MinimalGeneratingSet(Q)[2];
  as := List(MinimalGeneratingSet(N),IdFunc);
  bs := Concatenation(as,[x,y]);
  m := GroupHomomorphismByImages(P,P,bs,Concatenation(as,[y,(x*y)^-1]));
  if central then
    z := First(Elements(Centre(N)),w -> Order(w)=2);
    pi := NaturalHomomorphismByNormalSubgroup(P,Group(z*x^2));
    P := Image(pi);
    N := Image(pi,N);
    m := GroupHomomorphismByImages(P,P,List(bs,b->Image(pi,b)),List(bs,b->Image(pi,Image(m,b))));
  elif Order(x)=4 then
    N := ClosureGroup(N,x^2);
  fi;
  if Order(m)<>3 then Error("wrong order"); fi;
  q2 := Size(P)/Size(N);
  if q2<>4 then Error("wrong quotient order"); fi;
  for a in Difference(Elements(P),Elements(N)) do
    b := a^-1 * Image(m,a);
    cyc := [b,Image(m,b),Image(m^2,b)];
    S := Group(cyc{[1,2]});
    if Product(cyc)<>One(P) or not IsSubset(Centralizer(P,N),S) or
       Size(ClosureGroup(N,S))<>Size(P) or not IdGroup(S) in [[4,2],[8,4]] then
      Error("pointwise classification");
    fi;
  od;
  Print("POINTWISE CONTROL P=", IdGroup(P), " N=", IdGroup(N), " |P/N|=", q2,
        " E=",IdGroup(S)," fixed=",Number(Elements(P),a->Image(m,a)=a),"\n");
end;;
R2Control(CyclicGroup(4),SmallGroup(4,2),false);
R2Control(CyclicGroup(4),QuaternionGroup(8),false);
R2Control(SmallGroup(16,6),SmallGroup(4,2),false);
R2Control(SmallGroup(16,6),QuaternionGroup(8),true);
R2Control(SmallGroup(32,22),QuaternionGroup(8),true);
R2Control(SmallGroup(64,111),QuaternionGroup(8),true);

# Fixed-point counts for one order-three action on the two quotient axes.
Y := DirectProduct(CyclicGroup(4),SmallGroup(4,2));;
a := MinimalGeneratingSet(Image(Embedding(Y,1)))[1];;
V := MinimalGeneratingSet(Image(Embedding(Y,2)));;
b := V[1];; c := V[2];;
sig := GroupHomomorphismByImages(Y,Y,[a,b,c],[a,c,b*c]);;
Da := Group(b,c);; Db := Group(a);;
Cf := H -> Number(Elements(H), x -> Image(sig,x)=x);;
Print("DIAGONAL CONTROL |Fix Y|=", Cf(Y), " |Fix Da|=", Cf(Da),
      " |Fix Db|=",Cf(Db)," ratio=",Cf(Db)/Cf(Da),"\n");

P := SmallGroup(64,111);;
Nks := Filtered(NormalSubgroups(P),X-> Index(P,X)=4 and IdGroup(X)=[16,6]);;
pairs := Filtered(Cartesian(Nks,Nks), q ->
  AbelianInvariants(FactorGroup(P,q[1]))=[4] and AbelianInvariants(FactorGroup(P,q[2]))=[2,2]
  and Index(q[1],Intersection(q[1],q[2]))=4);;
A := AutomorphismGroup(P);;
O := OrbitsDomain(A,pairs,function(q,au) return List(q,H->Image(au,H)); end);;
Print("ORDER 64 ",Length(pairs)," ordered pairs in ",Length(O)," pair orbits, sizes=",List(O,Length),"\n");
QUIT;

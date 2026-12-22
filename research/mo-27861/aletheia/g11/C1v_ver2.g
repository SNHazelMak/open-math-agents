# Independent computations. Run with cwd g11. No output files opened by GAP.
SizeScreen([200,40]);;
Print("GAP ",GAPInfo.Version,"\n");
MaxP := function(n)
  if n=1 then return 1; fi;
  return Maximum(PrimeDivisors(n));
end;;

# Each automorphism acts diagonally on 1 + Length(t) full copies of K.
# On copy i+1, translations by the t[i]-torsion of Z(K) generate the kernel.
Build := function(K,A,t)
  local el,m,gens,a,v,j,x,z,g;
  el := AsSSortedList(K); m := Length(el); gens := [];
  for a in GeneratorsOfGroup(A) do
    v := List(el,x -> PositionSorted(el,Image(a,x)));
    Add(gens,PermList(Concatenation(List([0..Length(t)],j -> j*m+v))));
  od;
  z := Centre(K);
  for j in [1..Length(t)] do
    for g in GeneratorsOfGroup(Subgroup(z,Filtered(AsList(z),x -> IsOne(x^t[j])))) do
      Add(gens,PermList(Concatenation([1..j*m],List(el,x -> j*m+PositionSorted(el,x*g)))));
    od;
  od;
  return Group(gens,());
end;;

Cost := function(t,z)
  return Product(t,d -> Product(z,e -> Gcd(d,e)));
end;;

# Build primary types without the generator's weight recursion.
Types := function(z,b)
  local inv,pp,r,d,u,v;
  inv := AbelianInvariants(z);
  pp := Filtered(DivisorsInt(Exponent(z)),x -> x>1 and IsPrimePowerInt(x));
  r := [[]];
  for d in pp do
    for u in ShallowCopy(r) do
      v := Concatenation(u,[d]);
      while Cost(v,inv)<=b do Add(r,v); v := Concatenation(v,[d]); od;
    od;
  od;
  return r;
end;;

HolTests := function()
  local n,C,H,x,K,t,L,A,B,cn,good;
  good := 0;
  for n in [1,3,5,7,15,35] do
    C := CyclicGroup(n);
    H := Build(C,AutomorphismGroup(C),[n]);
    H := Image(IsomorphismPcGroup(H));
    if not IsTrivial(Centre(H)) or Size(AutomorphismGroup(H))<>Size(H)
      or Size(DerivedSubgroup(H))<>n or Size(H)<>n*Phi(n) then Error("Hol ",n); fi;
    t := AbelianInvariants(H);
    if n>1 and t<>AbelianInvariants(Units(ZmodnZ(n))) then Error("units"); fi;
    cn := NormalSubgroups(H);
    if ForAny(cn,D -> Size(D)>1 and Gcd(Size(D),n)=1) then Error("normal subgroup"); fi;
    Print("Hol ",n," t=",t," normal subgroups ",Length(cn),"\n");
    for x in [[2,1],[4,1],[8,3],[16,3],[18,3]] do
      if n>7 and x<>[2,1] then continue; fi;
      if n>=5 and x[1]>8 then continue; fi;
      K := SmallGroup(x);
      L := Build(K,AutomorphismGroup(K),t);
      B := DirectProduct(H,Image(IsomorphismPcGroup(L)));
      A := AutomorphismGroup(DirectProduct(H,K));
      if n=3 and x=[18,3] then
        if Size(A)<>144 or Size(B)<>72 then Error("negative control"); fi;
        Print("negative control ",Size(A)," vs ",Size(B),"\n");
      else
        if Size(A)<>Size(B) then Error("size ",n,x); fi;
        A := Image(IsomorphismPcGroup(A));
        if IdGroupsAvailable(Size(B)) then
          if IdGroup(A)<>IdGroup(B) then Error("product ID ",n,x); fi;
        elif IsomorphismGroups(A,B)=fail then Error("product ",n,x); fi;
        good := good+1;
        Print("product ",n," ",x," ok order ",Size(A),"\n");
      fi;
    od;
  od;
  Print("product positives ",good,"\n");
end;;

Brute := function(limit,cap)
  local n,i,K,A,Z,t,L,B,u,J,stats,ids;
  stats := [0,0,0,0,0]; ids := [];
  for n in [1..limit] do
    for i in [1..NrSmallGroups(n)] do
      K := SmallGroup(n,i); Z := Centre(K); A := AutomorphismGroup(K);
      stats[1] := stats[1]+1;
      if MaxP(Size(Centre(A)))>MaxP(Size(Z)) then Error("centre prime ",n,i); fi;
      if Size(A)>cap then continue; fi;
      stats[2] := stats[2]+1;
      for t in Types(Z,QuoInt(cap,Size(A))) do
        L := Build(K,A,t);
        if Size(L)<>Size(A)*Cost(t,AbelianInvariants(Z)) then Error("order"); fi;
        if MaxP(Size(Centre(L)))>MaxP(Size(Z)) then Error("twisted prime"); fi;
        stats[3] := stats[3]+1;
        if IsSolvableGroup(L) then L := Image(IsomorphismPcGroup(L)); fi;
        B := AutomorphismGroup(L);
        if n mod Size(B)<>0 then continue; fi;
        stats[4] := stats[4]+1;
        for u in Types(Centre(L),n/Size(B)) do
          if Size(B)*Cost(u,AbelianInvariants(Centre(L)))<>n then continue; fi;
          J := Build(L,B,u);
          stats[5] := stats[5]+1;
          if IdGroup(J)=[n,i] then
            if IdGroup(L)<>[n,i] then Error("two cycle ",n,i,t,u,IdGroup(L)); fi;
            Add(ids,[[n,i],t,u]);
          fi;
        od;
      od;
    od;
    if n mod 10=0 then Print("brute through ",n," ",stats,"\n"); fi;
  od;
  Print("BRUTE ",limit," ",cap," ",stats," loops ",ids,"\n");
end;;

if not IsBound(C1Large) then
  HolTests();
  Brute(50,128);
  Print("DONE\n");
fi;

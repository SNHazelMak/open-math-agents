Print("GAP ", GAPInfo.Version, "\n");
CheckMaximal := function(G,p,n)
  local z,zz,lcs,i,M,A,I,C,S,h,normal;
  z := Centre(G);
  zz := Size(Centre(G/z));
  lcs := LowerCentralSeriesOfGroup(G);
  if Size(G) <> p^n or Length(lcs) <> n or Size(z) <> p or
     z <> lcs[n-1] or AbelianInvariants(G) <> [p,p] or
     FrattiniSubgroup(G) <> lcs[2] or
     not ForAll([2..n],i->Size(lcs[i])=p^(n-i)) then
    Error("structure ",p,"^",n);
  fi;
  if Size(G) <= 729 then
    normal := NormalSubgroups(G);
    if not ForAll([0..n-2],i->Filtered(normal,h->Size(h)=p^i)=[lcs[n-i]]) then
      Error("normal subgroup ",p,"^",n);
    fi;
  fi;
  M := AutomorphismGroup(G);
  h := IsomorphismPermGroup(M);
  A := Image(h);
  I := Image(h,InnerAutomorphismsAutomorphismGroup(M));
  C := Centralizer(A,I);
  S := SylowSubgroup(A,p);
  if Size(C) <> p^2 or not IsElementaryAbelian(C) or not IsNormal(A,C) or
     Size(Intersection(C,I)) <> zz or not IsSubgroup(S,C) or not IsSubgroup(S,I) then
    Error("central automorphisms ",p,"^",n);
  fi;
  if n = 3 then
    if zz <> p^2 then Error("second centre at n=3"); fi;
    if p = 2 and IdGroup(G) = [8,3] then
      if IdGroup(A) <> [8,3] then Error("D8"); fi;
    elif IsNilpotentGroup(A) or Size(A) mod (p-1) <> 0 then
      Error("order p^3: ",p);
    fi;
  elif zz <> p or Size(S) < p^n or NilpotencyClassOfGroup(S) >= LogInt(Size(S),p)-1 then
    Error("Proposition 6 ",p,"^",n);
  fi;
  if Size(G) = 16 and IdGroup(G) = [16,7] then
    Print("D16: |C|=",Size(C)," |Z(Inn)|=",Size(Centre(I))," |C cap Inn|=",Size(Intersection(C,I)),"\n");
  fi;
  return [Size(A),Size(S),NilpotencyClassOfGroup(S)];
end;

HeisenbergCheck := function()
  local G,x,y,t,d,td;
  G := SmallGroup(27,3);
  x := MinimalGeneratingSet(G)[1];
  y := First(G,g->not IsOne(Comm(x,g)));
  t := GroupHomomorphismByImages(G,G,[x,y],[x*y,y]);
  d := GroupHomomorphismByImages(G,G,[x,y],[x^2,y]);
  td := GroupHomomorphismByImages(G,G,[x,y],[x^2*y^2,y]);
  if Exponent(G)<>3 or not ForAll([t,d,td],IsBijective) or
     Image(t,Image(d,x))=Image(td,x) or Image(t,Image(d,x))<>Image(td,x)*Comm(y,x) then
    Error("matrix section test");
  fi;
  Print("p=3 raw matrix lifts: composition differs on x by [y,x] of order ",Order(Comm(y,x)),"\n");
end;

HeisenbergCheck();
G := DihedralGroup(8);
Print("D8: |Z(G/Z)|=",Size(Centre(G/Centre(G))),"\n");
total := 0;
for pair in [[2,7],[3,6],[5,5],[7,4],[11,3],[13,3]] do
  p := pair[1];
  for n in [3..pair[2]] do
    hits := 0;
    for i in [1..NrSmallGroups(p^n)] do
      G := SmallGroup(p^n,i);
      if NilpotencyClassOfGroup(G) = n-1 then
        data := CheckMaximal(G,p,n);
        hits := hits+1;
      fi;
    od;
    total := total+hits;
    Print(p,"^",n," maximal class tested=",hits,"\n");
  od;
od;
Print("SmallGroups total=",total,"\n");
CheckFamilies := function(n)
  local R,X,U,a,SD,G;
  R := CyclicGroup(2^(n-1));
  X := GeneratorsOfGroup(R)[1];
  U := CyclicGroup(2);
  a := GroupHomomorphismByImages(R,R,[X],[X^(2^(n-2)-1)]);
  SD := SemidirectProduct(U,GroupHomomorphismByImages(U,Group(a),[GeneratorsOfGroup(U)[1]],[a]),R);
  for G in [DihedralGroup(2^n),QuaternionGroup(2^n),SD] do
    Print("family order=",2^n," [|Aut|, |Sylow|, class(Sylow)]=",CheckMaximal(G,2,n),"\n");
  od;
end;
for n in [8..10] do CheckFamilies(n); od;
Print("EXTRA_PASS\n");
QUIT;

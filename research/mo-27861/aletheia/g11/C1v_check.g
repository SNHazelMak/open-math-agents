# From g11. Read g10's functions and node lists without executing its drivers.
Read("../g10/C1_lib.g");
Read("../g10/C1_lista.g");
Read("../g10/C1_listb.g");
SizeScreen([200, 40]);;
Print("GAP ", GAPInfo.Version, "\n");

EmitCentres := function()
  local x, K, z, n, nodes;
  nodes := Set(Concatenation(LISTA,LISTB));
  for n in [2..511] do
    Add(nodes, [n,IdGroup(CyclicGroup(n))[2],Phi(n)]);
  od;
  for x in nodes do
    K := SmallGroup(x[1],x[2]);
    z := Centre(K);
    if IsTrivial(z) then Error("incorrect source ", x); fi;
    Print("Z ",x[1]," ",x[2]," ",ReplacedString(String(AbelianInvariants(z))," ",""),"\n");
  od;
  Print("CENTRES ",Length(nodes),"\n");
end;

# Faithful permutation action: Aut K acts on a copy of K and on each
# torsion block. Translations on distinct blocks generate the kernel.
AffineTwist := function(K,A,t)
  local blocks, gens, g, a, b, x, d, u, offset, v;
  blocks := Concatenation([AsSSortedList(K)],
    List(t, d -> Filtered(AsSSortedList(Centre(K)),x -> IsOne(x^d))));
  gens := [];
  for a in GeneratorsOfGroup(A) do
    v := [];
    for b in blocks do
      offset := Length(v);
      Append(v,List(b,x -> offset + PositionSorted(b,Image(a,x))));
    od;
    Add(gens,PermList(v));
  od;
  offset := Size(K);
  for b in blocks{[2..Length(blocks)]} do
    for g in GeneratorsOfGroup(Subgroup(Centre(K),b)) do
      u := Concatenation([1..offset],List(b,x -> offset + PositionSorted(b,x*g)));
      Add(gens,PermList(u));
    od;
    offset := offset + Length(b);
  od;
  return Group(gens,());
end;

CheckHol := function()
  local n, C, H, K, X, Y, x, A, U, ps, pair, t, p, data;
  for n in [3,5,7,11,13,15,33,35,51,65,77,21,39,55,91] do
    C := CyclicGroup(n);
    H := AffineTwist(C,AutomorphismGroup(C),[n]);
    if Size(H)<>n*Phi(n) or Size(AutomorphismGroup(H))<>Size(H)
       or not IsTrivial(Centre(H)) or AbelianInvariants(H)<>AbelianInvariants(Units(ZmodnZ(n))) then
      Error("Hol failure ",n);
    fi;
    Print("Hol ",n," ok\n");
    if n=3 or n=15 then
      for x in [[2,1],[4,1],[4,2],[8,3]] do
        K := SmallGroup(x);
        X := TwSmall(AutomorphismGroup(DirectProduct(H,K)));
        Y := DirectProduct(H,AffineTwist(K,AutomorphismGroup(K),AbelianInvariants(H)));
        if Size(X)<>Size(Y) or IsomorphismGroups(X,Y)=fail then Error("product failure ",n,x); fi;
        Print("product ",n," ",x," order ",Size(X)," ok\n");
      od;
    fi;
  od;
  for pair in [[1,[]],[3,[1,3]],[8,[2,4,8]],[12,[2,12]],[12,[2,6,6]],
               [20,[2,20]],[45,[15,15]],[72,[2,6,72]]] do
    ps := [];
    p := Maximum(3,pair[1]);
    for t in pair[2] do
      repeat p := NextPrimeInt(p);
      until Gcd(p-1,pair[1])=t and ForAll(ps,q -> (p-1) mod q<>0);
      Add(ps,p);
    od;
    U := Concatenation(List(ps,p -> AbelianInvariants(CyclicGroup(p-1))));
    data := SortedList(Filtered(List(U,r -> Gcd(r,pair[1])),r -> r>1));
    if data<>SortedList(AbelianInvariants(AbelianGroup(Filtered(pair[2],r -> r>1)))) then
      Error("CRT mismatch ",pair);
    fi;
    Print("gcd test ",pair," primes ",ps,"\n");
  od;
  # Negative control: S3 occurs as a direct factor twice.
  H := SymmetricGroup(3);
  if Size(AutomorphismGroup(DirectProduct(H,H)))<>72 then Error("negative control"); fi;
  Print("negative control |Aut(S3 x S3)|=72\n");
end;

CheckSmall := function(limit,cap)
  local n,i,K,A,Z,dat,t,L,Y,z,u,a,back,b,m,id,inv,count,rebuilt,ret,pass,
    edge,classes,lb,cost,central,centralA,normal,actual,pa,ctr,ids,subs;
  count := 0; rebuilt := 0; pass := 0; ret := 0; ctr := 0; ids := [];
  for n in [2..limit] do
    for i in [1..NrSmallGroups(n)] do
      K := SmallGroup(n,i);
      Z := Centre(K);
      if IsTrivial(Z) then continue; fi;
      A := AutomorphismGroup(K);
      if Size(A)>cap then continue; fi;
      count := count+1;
      dat := TwAutData(K);
      central := Filtered(AsList(Z),x -> ForAll(GeneratorsOfGroup(A),g -> Image(g,x)=x));
      centralA := Size(Centre(dat.P));
      classes := TwClasses(Z,QuoInt(cap,Size(A)));
      for t in classes do
        L := AffineTwist(K,A,t[1]);
        m := Size(L); z := Centre(L);
        if m <> t[2]*Size(A) then Error("affine size"); fi;
        cost := Product(List(t[1],d -> Number(central,x -> IsOne(x^d))));
        if Size(z)>cost*centralA then Error("lemma 9"); fi;
        rebuilt := rebuilt + 1;
        if m<=511 then
          Y := TwSmall(TwFMap(dat,t[1]));
          if IdGroup(L)<>IdGroup(Y) then Error("twist mismatch ",n,i,t); fi;
          ctr := ctr+1;
        fi;
        if IsTrivial(z) or n mod (m/Size(z))<>0 then continue; fi;
        lb := TwAutLB(L,z);
        if n=32 and i in [10,11,12,29] and lb<=n then Error("discrepancy unresolved ",i,t); fi;
        if m>511 and lb>n then continue; fi;
        if IsSolvableGroup(L) then L := Image(IsomorphismPcGroup(L)); fi;
        a := AutomorphismGroup(L);
        if Size(a)<lb then Error("lemma 8"); fi;
        pass := pass+1;
        if n mod Size(a)<>0 then continue; fi;
        for b in TwClasses(Centre(L),n/Size(a)) do
          if b[2]*Size(a)<>n then continue; fi;
          back := AffineTwist(L,a,b[1]);
          ret := ret+1;
          if IdGroup(back)=[n,i] then
            if m<>n or IdGroup(L)<>[n,i] then Error("counterexample ",n,i,t,b); fi;
            Add(ids,[n,i]);
          fi;
        od;
      od;
    od;
    Print("small n=",n," cumulative ",[count,rebuilt,ctr,pass,ret]," fixed=",ids,"\n");
  od;
end;

EmitCentres();
CheckSmall(32,2000);
CheckHol();
Print("DONE\n");
QUIT;

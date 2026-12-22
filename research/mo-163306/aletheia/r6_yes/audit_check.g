SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# --- Claim 3: block-triangular orbit matrices over F2 ---
F := GF(2);;
A := [[0,1],[1,1]]*One(F);; # companion of x^2+x+1
Assert(0, A^3 = IdentityMat(2,F));
Assert(0, A+A^2+IdentityMat(2,F) = NullMat(2,2,F));
bad := 0;
for v1 in [0,1] do for v2 in [0,1] do
  B := [[1,v1,v2],[0,A[1][1],A[1][2]],[0,A[2][1],A[2][2]]]*One(F);
  if B^3 <> IdentityMat(3,F) then bad := bad+1; fi;
  C := [[1,v1,v2],[0,1,0],[0,0,1]]*One(F);
  if C^2 <> IdentityMat(3,F) then bad := bad+1; fi;
od; od;
Print("matrix failures ",bad,"\n");

# --- R and centralizer on a concrete Case-2 triple ---
Rof := function(g)
  return ClosureGroup(CommutatorSubgroup(DerivedSubgroup(g),g), Agemo(DerivedSubgroup(g),2));
end;
LinesOf := function(p,n)
  return Filtered(MaximalSubgroups(p), g -> IsSubset(g,n));
end;

CheckOne := function(p)
  local noms, c4, c22, m, n, d, gs, hs, e, out, rp, rn;
  noms := NormalSubgroups(p);
  c4 := Filtered(noms, m -> Size(p/m)=4 and IsCyclic(p/m));
  c22 := Filtered(noms, n -> Size(p/n)=4 and IsElementaryAbelian(p/n));
  for m in c4 do
    for n in c22 do
      if Size(m)<>Size(n) or IdGroup(m)<>IdGroup(n) then continue; fi;
      d := Intersection(m,n);
      if Index(p,d)<>16 or ClosureGroup(m,n)<>p then continue; fi;
      gs := LinesOf(p,n);
      if Length(gs)<>3 then Error("not 3 lines"); fi;
      hs := List(gs, g -> Intersection(m,g));
      if Set(hs)<>Set(Filtered(MaximalSubgroups(m), h -> IsSubset(h,d))) then
        Error("H bijection"); fi;
      if Number(hs, h -> Index(m,h)=2 and IsSubset(h,d))<>3 then Error("H index"); fi;
      e := Centralizer(p,n);
      out := Index(e, Intersection(e,n));
      rp := Rof(p); rn := Rof(n);
      Print("id ",IdGroup(p)," |C_P(N):Z(N)|=",out,
            " R equal ",rp=rn," |R(P)/R(N)|=",Size(rp)/Size(rn),
            " G types ",Length(Set(List(gs,IdGroup))),
            " H types ",Length(Set(List(hs,IdGroup))),"\n");
      if out=4 and rp<>rn then Error("centralizer without R equality"); fi;
      return true;
    od;
  od;
  return false;
end;

Print("--- SG(32,21) ---\n");
CheckOne(SmallGroup(32,21));

Print("--- order 32 Case-2 M~N census ---\n");
s32 := [0,0,0]; # triples, H-types-1, centralizer-onto
for i in [1..NrSmallGroups(32)] do
  p := SmallGroup(32,i);
  noms := NormalSubgroups(p);
  c4 := Filtered(noms, m -> Size(p/m)=4 and IsCyclic(p/m));
  c22 := Filtered(noms, n -> Size(p/n)=4 and IsElementaryAbelian(p/n));
  for m in c4 do
    for n in c22 do
      if IdGroup(m)<>IdGroup(n) then continue; fi;
      d := Intersection(m,n);
      if Index(p,d)<>16 or ClosureGroup(m,n)<>p then continue; fi;
      gs := LinesOf(p,n);
      hs := List(gs, g -> Intersection(m,g));
      if Set(List(hs, h -> Index(m,h)))<>[2] then Error("bad H"); fi;
      s32[1] := s32[1]+1;
      if Length(Set(List(hs,IdGroup)))=1 then s32[2] := s32[2]+1; fi;
      if Index(Centralizer(p,n), Centralizer(n,n)) = 4 then
        s32[3] := s32[3]+1;
        if Rof(p)<>Rof(n) then Error("R gap at 32"); fi;
      fi;
    od;
  od;
od;
Print("order32 triples, all-H-iso, C-onto ",s32,"\n");

# --- central products: ALL C4-kernels, not only those containing u ---
Print("--- central products ---\n");
CheckCP := function(g)
  local q, j, z, prod, h, p, k, x, hits, allk, iso, rbad, onto;
  q := QuaternionGroup(8);
  j := First(Centre(q), v -> Order(v)=2);
  hits := 0; allk := 0; iso := 0; rbad := 0; onto := 0;
  for z in Filtered(Centre(g), v -> Order(v)=2) do
    prod := DirectProduct(g,q);
    h := NaturalHomomorphismByNormalSubgroup(prod, Subgroup(prod,
           [Image(Embedding(prod,1),z)*Image(Embedding(prod,2),j)]));
    p := Image(h);
    k := Image(h, Image(Embedding(prod,1)));
    x := Image(h, Image(Embedding(prod,2)));
    if Size(p)<>4*Size(g) or not IsTrivial(CommutatorSubgroup(x,k)) then Error("cp"); fi;
    if Index(Centralizer(p,k), Centre(k)) <> 4 then Error("expected external centralizer"); fi;
    onto := onto+1;
    if Rof(p)<>Rof(k) then rbad := rbad+1; fi;
    for m in NormalSubgroups(p) do
      if Size(p/m)<>4 or not IsCyclic(p/m) then continue; fi;
      allk := allk+1;
      if Index(p, Intersection(m,k))<>16 then Error("not case 2"); fi;
      if not (Size(FactorGroup(k, Intersection(k,m)))=4 and IsCyclic(FactorGroup(k, Intersection(k,m)))) then
        Error("restriction"); fi;
      hits := hits+1;
      if IdGroup(m)=IdGroup(k) then iso := iso+1; fi;
    od;
  od;
  return [onto, rbad, allk, hits, iso];
end;
tot := [0,0,0,0,0];
for n in [8,16,32] do
  for i in [1..NrSmallGroups(n)] do
    g := SmallGroup(n,i);
    if Maximum(AbelianInvariants(g))<4 then continue; fi;
    row := CheckCP(g);
    tot := tot+row;
  od;
od;
Print("cp <=32 [bases-with-u, R-bad, all-C4-kernels, case2-markings, iso] ",tot,"\n");

# --- involution count when a central involution lies in N\M ---
Print("--- involution formula ---\n");
p := AbelianGroup([4,2,2]);
# build Case 2 inside an abelian group of order 16: P/D = P itself if |P|=16
# Use C4 x C2^2 directly as P/D and lift trivially: P = C4 x C2^2.
gens := MinimalGeneratingSet(p);
# find subgroups
noms := NormalSubgroups(p);
found := false;
for m in noms do
  for n in noms do
    if Size(p/m)<>4 or not IsCyclic(p/m) then continue; fi;
    if Size(p/n)<>4 or not IsElementaryAbelian(p/n) then continue; fi;
    d := Intersection(m,n);
    if Index(p,d)<>16 then continue; fi;
    z := First(Filtered(n, x -> Order(x)=2 and not x in m), x -> true);
    if z=fail then continue; fi;
    I := function(s) return Number(s, x -> x^2=One(s)); end;
    gs := Filtered(MaximalSubgroups(p), g -> IsSubset(g,n));
    hs := List(gs, g -> Intersection(m,g));
    ok := I(n)=2*I(d) and ForAll([1..3], i -> I(gs[i])=2*I(hs[i]));
    Print("abelian formula ",ok," I(D)=",I(d)," I(N)=",I(n)," I(M)=",I(m),"\n");
    found := true;
    break;
  od;
  if found then break; fi;
od;
if not found then Error("no abelian test"); fi;

# --- orbit example: confirm log and block form of tau^d on Omega1 ---
Print("--- orbit example ---\n");
CheckMoved := function(r)
  local p,z,v,w,n,m,d,gens,imgs,a,orbit,om,basis,mat,ad,ord;
  p := DirectProduct(CyclicGroup(4),ElementaryAbelianGroup(4),ElementaryAbelianGroup(2^r));
  z := First(Image(Embedding(p,1)),x->Order(x)=4);
  v := MinimalGeneratingSet(Image(Embedding(p,2)));
  w := MinimalGeneratingSet(Image(Embedding(p,3)));
  n := Subgroup(p,Concatenation([z],w));
  m := Subgroup(p,Concatenation(v,[w[1]*z^2],w{[2..r]}));
  d := Intersection(m,n);
  gens := Concatenation([z],v,w);
  imgs := [z,v[2],v[1]*v[2]];
  if r=2 then Append(imgs,[w[2],w[1]*w[2]]);
  else Append(imgs,[w[1],w[1]*w[2],w[2]*w[3]]); fi;
  a := GroupHomomorphismByImages(p,p,gens,imgs);
  orbit := function(h)
    local k,l; k := Image(a,h); l := 1;
    while k<>h do k := Image(a,k); l := l+1; od; return l;
  end;
  Print("r=",r," |tau|=",Order(a)," orbits ",List([m,d],orbit)," Dfixed-by-tau? ",Image(a,d)=d,"\n");
  # action of a^d on Omega1(P/D)
  ad := a^orbit(d);
  om := Filtered(p, x -> x^2 in d);
  # Omega1(P/D) = {x in P : x^2 in D}/D, a subgroup because P/D is abelian of exponent 4
  # Represent by elements, reduce mod D, apply ad.
  reps := [];
  for x in om do
    if not ForAny(reps, y -> x*y^-1 in d) then Add(reps, x); fi;
  od;
  Print("  |Omega1|=",Length(reps)," ad fixes M ",Image(ad,m)=m," ad order ",Order(ad),"\n");
end;
CheckMoved(2); CheckMoved(3);

# Aut orders cited for the withdrawn order-64 pairs
Print("--- aut orders ---\n");
for i in [67,91,199] do
  Print(i," ",Size(AutomorphismGroup(SmallGroup(64,i))),"\n");
od;
QUIT;

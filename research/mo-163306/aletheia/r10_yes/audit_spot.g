SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# 1. Commutator identity used in Proposition A.
G := SmallGroup(32,6);; # D8 x C4, nonabelian
badid := 0;; ntry := 0;;
gens := GeneratorsOfGroup(G);;
for a in gens do for b in gens do
  ntry := ntry + 1;
  lhs := Comm(a,b);
  rhs := a^-2 * (a*b^-1)^2 * b^2;
  if lhs <> rhs then badid := badid + 1; fi;
od; od;
# also random products
elts := List([1..40], i -> Random(G));;
for a in elts do for b in elts do
  ntry := ntry + 1;
  if Comm(a,b) <> a^-2 * (a*b^-1)^2 * b^2 then badid := badid + 1; fi;
od; od;
Print("commutator-identity failures=", badid, " trials=", ntry, "\n");

# 2. x^2+x+1 irreducible over GF(2); GL(2,2) line stabiliser.
x := X(GF(2), "x");;
f := x^2 + x + 1;;
Print("x2+x+1 factors=", Factors(f), "\n");
gl := GL(2,2);;
v := [1,0]*Z(2)^0;;
stab := Stabilizer(gl, v, OnLines);;
Print("GL22 order=", Size(gl), " line-stab order=", Size(stab), " has-order-3=", ForAny(stab, g -> Order(g)=3), "\n");
Print("AutC4 order=", Size(AutomorphismGroup(CyclicGroup(4))), "\n");

# 3. Preimage of every line in C4^3, including the diagonal.
A := AbelianGroup([4,4,4]);;
gensA := GeneratorsOfGroup(A);;
twoA := Subgroup(A, List(gensA, g -> g^2));;
# lines of A/2A
V := A/twoA;;
nonzero := Filtered(Elements(V), z -> not IsOne(z));;
seen := [];; types := [];;
for z in nonzero do
  L := Subgroup(V, [z]);
  if L in seen then continue; fi;
  Add(seen, L);
  pre := PreImage(NaturalHomomorphismByNormalSubgroup(A, twoA), L);
  Add(types, IdGroup(pre));
od;
Print("line-preimage types=", types, " nlines=", Length(types), "\n");

# diagonal explicitly
hom := NaturalHomomorphismByNormalSubgroup(A, twoA);;
diag := (gensA[1]*gensA[2]*gensA[3]);;
Ldiag := Subgroup(V, [Image(hom, diag)]);;
prediag := PreImage(hom, Ldiag);;
Print("diagonal preimage=", IdGroup(prediag), " squares order=", Size(Subgroup(prediag, List(Elements(prediag), g->g^2))), "\n");

# 4. For B = C4^2 x C2^2, every R with B/R ~ C4 x C2^2 has |R cap 2B| = 2.
B := AbelianGroup([4,4,2,2]);;
subs := SubgroupsSolvableGroup(B);;
nR := 0;; badR := 0;;
twoB := Subgroup(B, List(GeneratorsOfGroup(B), g -> g^2));;
Print("|2B|=", Size(twoB), "\n");
for R in subs do
  if Size(R) <> 4 then continue; fi;
  Q := B/R;
  if not IsAbelian(Q) then continue; fi;
  inv := AbelianInvariants(Q);
  if inv <> [2,2,4] and inv <> [4,2,2] then continue; fi;
  nR := nR + 1;
  inter := Size(Intersection(R, twoB));
  if inter <> 2 then badR := badR + 1; Print("bad inter ", inter, " inv ", AbelianInvariants(R), "\n"); fi;
od;
Print("R-count=", nR, " bad-intersections=", badR, "\n");

# 5. Proposition A including square character, orders 32 and 64, d=3, Case 2.
badA := 0;; np := 0;; ngrp := 0;;
for n in [32,64] do
  for i in [1..NrSmallGroups(n)] do
    P := SmallGroup(n, i);
    if RankPGroup(P) <> 3 then continue; fi;
    Ph := FrattiniSubgroup(P);
    norms := NormalSubgroups(P);
    C4k := Filtered(norms, X -> Index(P,X)=4 and IsCyclic(P/X));
    V4k := Filtered(norms, X -> Index(P,X)=4 and IsElementaryAbelian(P/X) and Size(P/X)=4);
    if C4k = [] then continue; fi;
    ngrp := ngrp + 1;
    for M in C4k do
      for N in V4k do
        if Size(ClosureGroup(M,N)) <> n then continue; fi;
        np := np + 1;
        D := Intersection(M, N);
        K := ClosureGroup(M, Ph);
        if Intersection(N, K) <> Ph then badA := badA + 1; fi;
        if D <> Intersection(M, Ph) then badA := badA + 1; fi;
        if Index(Ph, D) <> 2 then badA := badA + 1; fi;
        # square character: x^2 in D iff x in K
        # test on a generating set and all elements if small
        for x in Elements(P) do
          if (x^2 in D) <> (x in K) then badA := badA + 1; break; fi;
        od;
      od;
    od;
  od;
od;
Print("propA groups=", ngrp, " pairs=", np, " violations=", badA, "\n");

# 6. Equivariance spot: for each auto of a few groups, sigma(D)=D iff sigma(K)=K.
badE := 0;; nE := 0;;
for pair in [[32,26],[32,6],[64,32],[64,138],[16,10]] do
  P := SmallGroup(pair[1], pair[2]);
  if RankPGroup(P) <> 3 then Print("skip rank ", pair, " rank ", RankPGroup(P), "\n"); continue; fi;
  Ph := FrattiniSubgroup(P);
  norms := NormalSubgroups(P);
  C4k := Filtered(norms, X -> Index(P,X)=4 and IsCyclic(P/X));
  V4k := Filtered(norms, X -> Index(P,X)=4 and IsElementaryAbelian(P/X));
  autos := AutomorphismGroup(P);
  # sample at most 40 autos
  sample := [];;
  k := 0;;
  for s in autos do
    k := k + 1;
    if k > 40 then break; fi;
    Add(sample, s);
  od;
  for M in C4k do
    for N in V4k do
      if Size(ClosureGroup(M,N)) <> Size(P) then continue; fi;
      D := Intersection(M,N);
      K := ClosureGroup(M, Ph);
      for s in sample do
        nE := nE + 1;
        sD := Subgroup(P, List(GeneratorsOfGroup(D), g -> Image(s, g)));
        sK := Subgroup(P, List(GeneratorsOfGroup(K), g -> Image(s, g)));
        if (sD = D) <> (sK = K) then badE := badE + 1; fi;
      od;
    od;
  od;
od;
Print("equivariance checks=", nE, " failures=", badE, "\n");

QUIT;

# A5: construct p-groups with r>=2 beyond the equality edges already scanned,
# and test local Lp5b claims whenever a(Syl_p Aut) = a(P).
SetPrintFormattingStatus("*stdout*", false);;
LoadPackage("autpgrp");;

LogP := function(n, p)
  if n <= 1 then return 0; fi;
  return LogInt(n, p);
end;

RankAt := function(G, p, target)
  local best, visit;
  best := 0;
  visit := function(C)
    local E, cc, c, D;
    if LogP(Size(C), p) <= best then return; fi;
    E := Omega(Centre(C), p, 1);
    best := Maximum(best, LogP(Size(E), p));
    if best >= target or IsAbelian(C) then return; fi;
    cc := Filtered(ConjugacyClasses(C),
            c -> Size(c) > 1 and Order(Representative(c)) = p);
    for c in cc do
      if best >= target then return; fi;
      D := Centralizer(C, Representative(c));
      if LogP(Size(D), p) > best then visit(D); fi;
    od;
  end;
  visit(G);
  return best;
end;

# Semidirect product E rtimes <g>, E elementary of rank n, g order p,
# action given by a unipotent matrix X = g-1 with X^p = 0.
SemidirectUnip := function(p, n, X)
  local E, gens, mats, gmat, i, P;
  E := ElementaryAbelianGroup(p ^ n);
  gmat := IdentityMat(n, GF(p)) + X * One(GF(p));
  if Order(gmat) <> p then return fail; fi;
  mats := [gmat];
  P := SemidirectProduct(Group(gmat), GF(p)^n);
  # SemidirectProduct with a matrix group acts on the vector space.
  return Image(IsomorphismPcGroup(P));
end;

Report := function(tag, P, p)
  local Cen, S, F, r, d, a, Ainfo, A, Y, b, syl, autlog;
  if P = fail or not IsPGroup(P) then
    Print(tag, " FAIL construct\n");
    return;
  fi;
  Cen := Centre(P); S := Omega(Cen, p, 1); F := FrattiniSubgroup(P);
  r := LogP(Size(S), p); d := LogP(Index(P, F), p);
  a := RankAt(P, p, d * r + 2);
  Print(tag, " |P|=", Size(P), " d=", d, " r=", r, " a=", a,
        " S<=Phi=", IsSubgroup(F, S), " class=", NilpotencyClassOfGroup(P),
        " dr=", d * r, "\n");
  if r < 2 or a < d * r then return; fi;
  A := AutomorphismGroupPGroup(P);
  if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
    Y := A.agAutos;
    autlog := LogP(A.size, p);
    syl := autlog;
  else
    Y := Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), p)));
    autlog := LogP(Size(AutomorphismGroup(P)), p);
    syl := LogP(Size(Y), p);
  fi;
  b := RankAt(Y, p, a + 1);
  Print(tag, " SYL a=", a, " b=", b, " sylLog=", syl, " autLog=", autlog, "\n");
  if b = a then
    Print(tag, " EQUALITY EDGE\n");
  fi;
end;

Print("BEGIN CONSTRUCT\n");
for id in [328, 330, 2, 3] do
  Report(Concatenation("known256or8-", String(id)), SmallGroup(256, id), 2);
od;
for id in [2, 3] do
  Report(Concatenation("known8-", String(id)), SmallGroup(8, id), 2);
od;
# p=2, n=6, two length-2 blocks and two fixed: X with rank 4, X^2=0.
# Basis e1,e2,e3,e4,e5,e6. X e1=e2, X e3=e4, X others 0. Fixed dim = 4 not 2.
# For fixed dim 2 and n=7: X rank 5, but X^2=0 implies rank X <= n - rank X? 
# Jordan length <=2: number of blocks = dim ker = n - rank X. Want ker dim 2, rank X = n-2.
MatX := NullMat(7, 7, GF(2));
# X sends e1->e2, e3->e4, e5->e6, and e7 fixed? That's rank 3, ker dim >=4.
# To get ker dim 2 with X^2=0, rank X = 5, so 5 independent images in a 2-dim? 
# im X subset ker X, so rank X <= dim ker. Thus dim ker >= n/2. For n=7, dim ker >= 4.
# So r >= 4 for a single C2 action with X^2=0. Then d = r+1 >= 5, dr >= 20, |P|=2^8, impossible a>=20.
Print("note: C2-semidirect exponent constraints recorded in comments\n");

# Class-2 exponent-p groups via alternating forms, p=3, dim V=4, centre rank 2.
# P = V x S with [ , ] : wedge V -> S. a = r + max isotropic.
# For equality need a >= d r = 4*2 = 8, but |P|=3^{6}, a<=6. Impossible.
# Try d=3, r=2, p=3: dr=6, |P| needs >= 3^{6+3-1}=3^8=6561.
# Build exponent 3 class 2 of order 3^8: V dim 3, S dim 5? d=3, if Phi=P'=Z dim r=2, order 3^5.
# a >= 6 impossible in order 3^5. Need larger centre or higher exponent so d stays small while order grows.

# Two-generator class-3 group of order 2^9 with centre C2^2.
# pc presentation: generators x,y,z,c1,c2 and higher.
# Use GAP PcGroupFpGroup.

Make2Gen := function(p, rels, gens)
  local F, fam, G, H;
  F := FreeGroup(gens);
  fam := List(rels, r -> r(F));
  G := F / fam;
  if not IsFinite(G) then return fail; fi;
  if Size(G) > p ^ 12 then return fail; fi;
  H := Image(IsomorphismPcGroup(G));
  return H;
end;

# p=2: <x,y | x^8=y^8=1, [x,y]=z, z^2=1, [z,x]=c, [z,y]=d, c^2=d^2=1, c,d central,
# x^2, y^2 expressed... keep it simple and let GAP compute.
# Family: modular-like with an extra central C2.
F := FreeGroup("x", "y", "z", "c");
# We'll build several presentations in a list of relator functions.

Tries := [];

# Presentation helper: relators as words in FreeGroup(2) or more, then quotient.
AddTry := function(name, ngens, relwords)
  local F, G, P;
  F := FreeGroup(ngens);
  G := F / relwords(F);
  if not (HasIsFinite(G) or IsFinite(G)) then
    Print(name, " infinite or unknown\n");
    return;
  fi;
  if Size(G) = infinity or Size(G) > 2 ^ 14 then
    Print(name, " too big ", Size(G), "\n");
    return;
  fi;
  P := Image(IsomorphismPcGroup(G));
  Report(name, P, SmallestRootInt(Size(P)));
end;

# 1. Central product style: extraspecial 2^{1+4} times extra central, order 64, known range.
# 2. Heisenberg over F_2 with larger centre by making commutators independent but
#    adding p-th powers in the centre to increase order without increasing d.

# p odd exponent-p class 2: generators x1..xd, z1..zr, commutators prescribed, all p-powers 1.
BuildAlt := function(p, d, r, comm)
  # comm is a function (i,j) -> exponent vector in k^r, for i<j
  local ng, F, rels, i, j, k, w, G, P, xi, zi;
  ng := d + r;
  F := FreeGroup(ng);
  rels := [];
  for i in [1 .. ng] do
    Add(rels, F.(i) ^ p);
  od;
  for i in [1 .. r] do
    for j in [1 .. ng] do
      Add(rels, Comm(F.(d + i), F.(j)));
    od;
  od;
  for i in [1 .. d] do
    for j in [i + 1 .. d] do
      w := One(F);
      for k in [1 .. r] do
        w := w * F.(d + k) ^ Int(comm(i, j)[k]);
      od;
      Add(rels, Comm(F.(i), F.(j)) / w);
    od;
  od;
  G := F / rels;
  if not IsFinite(G) or Size(G) <> p ^ ng then
    return fail;
  fi;
  return Image(IsomorphismPcGroup(G));
end;

# random-ish alternating forms for small d,r where a could meet dr.
# d=2, r=2: dr=4, group order p^{4} if class 2 exponent p with Z=P' rank 2.
# a = 2 + max isotropic. V is 2-dimensional, isotropic max dim 1 if form nonzero, a=3 < 4.
# So class-2 exponent-p never hits equality for r>=2, as proved. Skip those.

# Higher exponent: d=2, r=2, order p^6 or p^7.
# <x,y | x^{p^2}=z1, y^{p^2}=z2, [x,y]=z1, z1^p=z2^p=1, z central, [x,y]^p=1>
# Let me use polycyclic collection via a straightforward fp group.

p := 3;
F := FreeGroup("x", "y");
x := F.1; y := F.2;
# This may not be finite without enough relations. Use Pc presentation directly.
Print("pc constructions\n");

# GAP: PcGroup by collector. Use GroupHomomorphism and extensions.
# Extension of C_p^r by a known group.

ExtendCentral := function(Q, p, r, cocycle)
  # cocycle: function of pairs of pcgs indices? Simpler: use
  # DirectProduct with C_p^r and then a non-split twist is hard.
  return fail;
end;

# Wreath product C_p wr C_p has r=1. C_p wr C_{p^2}.
W := WreathProduct(CyclicGroup(2), CyclicGroup(4));
Report("C2wrC4", Image(IsomorphismPcGroup(W)), 2);

W := WreathProduct(CyclicGroup(2), CyclicGroup(2));
Report("C2wrC2", Image(IsomorphismPcGroup(W)), 2);

W := WreathProduct(ElementaryAbelianGroup(4), CyclicGroup(2));
Report("C2^2wrC2", Image(IsomorphismPcGroup(W)), 2);

W := WreathProduct(CyclicGroup(3), CyclicGroup(3));
Report("C3wrC3", Image(IsomorphismPcGroup(W)), 3);

W := WreathProduct(CyclicGroup(3), CyclicGroup(9));
Report("C3wrC9", Image(IsomorphismPcGroup(W)), 3);

# Central product of two groups of order 32 with identified centres, if possible.
# Use DirectProduct and quotient by a diagonal in the centres.
CentralProductDiag := function(A, B, p)
  local D, ZA, ZB, a, b, N, Q;
  D := DirectProduct(A, B);
  ZA := Omega(Centre(A), p, 1);
  ZB := Omega(Centre(B), p, 1);
  if Size(ZA) <> p or Size(ZB) <> p then return fail; fi;
  a := Image(Embedding(D, 1), GeneratorOfGroup(ZA)[1]);
  # GeneratorOfGroup may fail; use MinimalGeneratingSet
  a := Image(Embedding(D, 1), MinimalGeneratingSet(ZA)[1]);
  b := Image(Embedding(D, 2), MinimalGeneratingSet(ZB)[1]);
  N := Subgroup(D, [a * b]);
  if not IsNormal(D, N) then return fail; fi;
  return Image(IsomorphismPcGroup(D / N));
end;

for id in [2, 3, 4] do
  P := CentralProductDiag(SmallGroup(8, id), SmallGroup(8, 3), 2);
  Report(Concatenation("cp8-", String(id)), P, 2);
od;

# Semidirect C2^6 rtimes C2 with X^2=0, ker dim 4, so r>=4, d=5, order 128.
# Already in scanned range. Do C2^8 rtimes C4 or C2^2.
# Matrix group of order 4 acting on (GF2)^6.
mats := [];
MatX := NullMat(6, 6, GF(2));
MatX[1][2] := Z(2)^0; MatX[3][4] := Z(2)^0;
Amat := IdentityMat(6, GF(2)) + MatX;
Print("order Amat ", Order(Amat), "\n");
Gmat := Group(Amat);
P := Image(IsomorphismPcGroup(SemidirectProduct(Gmat, GF(2)^6)));
Report("sd-C2^6-rt-C2", P, 2);

# Larger: (GF2)^8 rtimes C2, X rank 4, ker dim 4, r~4, d=5, dr=20, order 2^9=512, a<=8<20. No.
# (GF2)^8 rtimes C2^2 might have smaller d relative to a.
# Skip impossible dr.

# Two-generator order 512 via iterated cyclic extensions is hard.
# Sample SmallGroups of order 512 in a band, cheap filter, Aut only if a>=dr and r>=2.
Print("SAMPLE 512\n");
# High SmallGroup ids at order 512 are slow to construct; stay in the fast prefix.
ids := [1 .. 120];
nHit := 0;
for i in ids do
  P := SmallGroup(512, i);
  if IsAbelian(P) then continue; fi;
  S := Omega(Centre(P), 2, 1);
  F := FrattiniSubgroup(P);
  r := LogP(Size(S), 2); d := LogP(Index(P, F), 2);
  if r < 2 or not IsSubgroup(F, S) then continue; fi;
  if d * r > 1 + 9 - d then continue; fi;
  a := RankAt(P, 2, d * r);
  if a < d * r then continue; fi;
  nHit := nHit + 1;
  Report(Concatenation("SG512-", String(i)), P, 2);
  if nHit >= 6 then break; fi;
od;
Print("512 sample hits ", nHit, "\n");
Print("END CONSTRUCT\n");
QUIT;

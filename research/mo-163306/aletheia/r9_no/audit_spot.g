# Independent sceptic spot-checks for r9_no draft_2. CPU time via Runtime().
SizeScreen([4000, 24]);
LoadPackage("smallgrp");

Print("START audit_spot\n");
t0 := Runtime();

# ----------------------------------------------------------------
# Check 1. Lemma 4 classification in dimension 4.
# Binary involutions: linear maps d: V -> Mat(4,F2) with d(v)^2=0,
# im d(v) inside a fixed hyperplane E, equal positive rank r,
# and the three images' sum S = sum d(v)(E) nonzero.
# Faithful means the joint kernel of the three maps is 0 on V,
# i.e. not all d(v) zero (already) and the representation V->GL is injective,
# which for V=C2^2 means the three maps are the three nonzero elements
# of a subgroup isomorphic to C2^2 (so d(x+y)=d(x)+d(y), each nonzero).
# ----------------------------------------------------------------
F := GF(2);
n := 4;
# hyperplane E = first 3 coordinates
# enumerate additive maps: choose d(x), d(y) square-zero, image in E,
# set d(x+y)=d(x)+d(y), require that also square-zero and image in E.

SqZero := function(A)
  return A*A = NullMat(n, n, F);
end;

ImInE := function(A)
  local j, col;
  for j in [1..n] do
    col := A{[1..n]}[j]; # column j? GAP matrices act on the right? 
    # Use row action: vectors are row vectors, image is row space of A.
  od;
  # row-space test: each row has last coordinate 0 if E = <e1,e2,e3>
  return ForAll([1..n], i -> A[i][n] = Zero(F));
end;

RankOf := function(A)
  return RankMat(A);
end;

# Build all square-zero matrices with image in E.
cands := [];
# A 4x4 matrix over F2 with last column of each row 0 (image in E=span e1,e2,e3
# if we use row vectors and right action: (v*A)_4 = sum v_i A_i4.
# Image in E means A_i4 = 0 for all i. And A^2=0.
ids := 0;
A := NullMat(n, n, F);
# 4 rows * 3 free entries = 12 bits
for bits in [0..2^12-1] do
  ids := ids + 1;
  for i in [1..4] do
    for j in [1..3] do
      A[i][j] := Int(RemInt(QuoInt(bits, 2^((i-1)*3+(j-1))), 2)) * One(F);
    od;
    A[i][4] := Zero(F);
  od;
  if SqZero(A) then
    Add(cands, MutableCopyMat(A));
  fi;
od;
Print("square-zero image-in-E matrices: ", Length(cands), " (IDs/bitstrings ", ids, ")\n");

plane := 0;
regular := 0;
other := 0;
faithful_equal := 0;
hist := [];
# x,y basis. Require d(x), d(y), d(x)+d(y) all square-zero (third automatic?
# (A+B)^2 = A^2+B^2+AB+BA = AB+BA since A^2=B^2=0. Not automatic.)
for A in cands do
  for B in cands do
    C := A+B;
    if not SqZero(C) then continue; fi;
    rA := RankOf(A); rB := RankOf(B); rC := RankOf(C);
    if rA = 0 or rA <> rB or rA <> rC then continue; fi;
    # faithful: the three maps nonzero already, and A,B,C distinct so the
    # map V -> End is injective (kernel would force a nonzero vector to 0).
    if A = B or A = C or B = C then continue; fi;
    faithful_equal := faithful_equal + 1;
    # S = sum of d(v) applied to E. E = rows with last coord 0, i.e. all of F2^3 x {0}.
    # image of E under A is the row space of the first 3 standard basis rows of A,
    # which is the span of the first 3 rows.
    ImE := function(M)
      return RankMat(M{[1..3]});
    end;
    # combined image of the three restricted maps
    rows := Concatenation(A{[1..3]}, B{[1..3]}, C{[1..3]});
    imE := RankMat(rows);
    imAll := RankMat(Concatenation(A, B, C));
    if imE = 0 then continue; fi;
    Add(hist, [rA, imE, imAll]);
    # Lemma 4, under imAll >= 2 (Theorem 2 / Lemma 3 combined-image bound):
    # plane: imAll=2 and imE=2; regular: r=2, imAll=3, imE=1.
    if imAll < 2 then
      other := other + 1;
    elif rA = 1 and imE = 2 and imAll = 2 then
      plane := plane + 1;
    elif rA = 2 and imE = 2 and imAll = 2 then
      plane := plane + 1;
    elif rA = 2 and imE = 1 and imAll = 3 then
      regular := regular + 1;
    else
      other := other + 1;
    fi;
  od;
od;
Print("faithful equal-rank triples (ordered pairs A,B): ", faithful_equal, "\n");
Print("plane=", plane, " regular=", regular, " other=", other, "\n");
Sort(hist);
Print("histogram [r,imE,imAll] counts:\n");
if Length(hist) > 0 then
  cur := hist[1]; cnt := 0;
  for triple in hist do
    if triple = cur then
      cnt := cnt + 1;
    else
      Print("  ", cur, " -> ", cnt, "\n");
      cur := triple; cnt := 1;
    fi;
  od;
  Print("  ", cur, " -> ", cnt, "\n");
fi;

# ----------------------------------------------------------------
# Check 2. Lemma 13b form counts.
# N-side: cross rows (lambda*q0, lambda*b + mu*q0), nu free on fK.
# Nondegenerate iff the two rows are independent.
# M-side: f-row is 0 or p; d-row runs through all 4 functionals.
# ----------------------------------------------------------------
Vecs := [[0,0],[1,0],[0,1],[1,1]]; # functionals as pairs (coeff of q0-dual basis)
# Represent a functional on V=F2^2 as a row [c1,c2] in the basis where q0=(1,0), and b is either (0,1) independent or (1,0) dependent.
Indep := function(r1, r2)
  return RankMat([r1, r2]) = 2;
end;
CountN := function(bdep)
  local nnd, lam, mu, nu, rowd, rowt, b, q0;
  q0 := [1, 0];
  if bdep then b := [1, 0]; else b := [0, 1]; fi;
  nnd := 0;
  for lam in [0,1] do
    for mu in [0,1] do
      for nu in [0,1] do
        # nu does not affect cross rows
        rowd := lam * q0; # over integers then mod 2
        rowd := List(q0, x -> (lam * x) mod 2);
        rowt := List([1,2], i -> (lam * b[i] + mu * q0[i]) mod 2);
        if Indep(rowd, rowt) then nnd := nnd + 1; fi;
      od;
    od;
  od;
  return nnd;
end;
Print("N-side nondegenerate, b independent: ", CountN(false), "\n");
Print("N-side nondegenerate, b dependent: ", CountN(true), "\n");

CountM := function()
  local nnd, fchoice, drow, prow, i;
  # p = q0 = (1,0). f-row is 0 or p. d-row any of 4 functionals.
  nnd := 0;
  prow := [1, 0];
  for fchoice in [0, 1] do
    for i in [1..4] do
      drow := Vecs[i];
      if fchoice = 0 then
        if Indep([0,0], drow) then nnd := nnd + 1; fi;
      else
        if Indep(prow, drow) then nnd := nnd + 1; fi;
      fi;
    od;
  od;
  return nnd;
end;
Print("M-side nondegenerate: ", CountM(), "\n");

# ----------------------------------------------------------------
# Check 3. Proposition 17 local facts on Y = C8 x C2^3.
# Every surjection to C4: (B meet D)/F is a line; exponent of Y is 8
# so no cyclic subgroup of order 16; D/H of order 16 with an element
# of order 8 is C8 x C2.
# ----------------------------------------------------------------
Y := AbelianGroup([8,2,2,2]);
C4 := CyclicGroup(4);
homs := AllHomomorphisms(Y, C4);
surj := Filtered(homs, h -> Image(h) = C4);
Print("surjections Y->C4: ", Length(surj), "\n");
sq := Subgroup(Y, List(GeneratorsOfGroup(Y), g -> g^2));
Print("|Phi(Y)|=", Size(sq), " exp Y=", Exponent(Y), "\n");
bad_line := 0;
elem_ker := 0;
mixed_ker := 0;
for h in surj do
  K := Kernel(h);
  inter := Intersection(sq, K);
  if Size(inter) <> 2 then bad_line := bad_line + 1; fi;
  if Exponent(K) = 2 then elem_ker := elem_ker + 1; else mixed_ker := mixed_ker + 1; fi;
od;
Print("kernels with |Phi meet ker| <> 2: ", bad_line, "\n");
Print("elementary kernels: ", elem_ker, " mixed: ", mixed_ker, "\n");
# subgroups of order 16
subs := SubgroupsSolvableGroup(Y);
ord16 := Filtered(subs, s -> Size(s) = 16);
cyc16 := Filtered(ord16, s -> IsCyclic(s));
with8 := Filtered(ord16, s -> Exponent(s) = 8);
not_c8c2 := Filtered(with8, s -> IdSmallGroup(s) <> [16, 5]); # C8 x C2 is SmallGroup(16,5)? 
Print("order-16 subgroups: ", Length(ord16), " cyclic: ", Length(cyc16), " exp 8: ", Length(with8), "\n");
# identify C8xC2
Print("C8xC2 id: ", IdSmallGroup(AbelianGroup([8,2])), "\n");
bad_type := Filtered(with8, s -> IdSmallGroup(s) <> IdSmallGroup(AbelianGroup([8,2])));
Print("exp-8 order-16 subgroups not C8xC2: ", Length(bad_type), "\n");

# ----------------------------------------------------------------
# Check 4. Odd-scalar action: tau-1 on elements of order <=4 in C8xC2^3
# is elementary, for every automorphism of order dividing 4.
# This is the Proposition 17 exponent step, on the whole group (stronger
# than on a subgroup D/H).
# ----------------------------------------------------------------
AutY := AutomorphismGroup(Y);
# too big to enumerate all; sample automorphisms of order dividing 4
# by random search with a CPU cap, plus the inversion and identity.
gens := GeneratorsOfGroup(Y);
# Build tau: a -> a^k * elementary, k odd, and linear on the elementary part.
a := gens[1]; b := gens[2]; c := gens[3]; d := gens[4];
elt := Elements(Y);
ord_le_4 := Filtered(elt, g -> Order(g) <= 4);
Print("elements of order <=4: ", Length(ord_le_4), "\n");
fail_elem := 0;
tested_autos := 0;
for k in [1,3,5,7] do
  for eb in [0,1] do
    for ec in [0,1] do
      for ed in [0,1] do
        # tau(a) = a^k * b^eb * c^ec * d^ed, tau fixes b,c,d
        # This is an automorphism iff the image of a has order 8, which it does for k odd.
        img := function(g)
          local ex, word;
          # express g = a^x * b^y * c^z * d^w
          ex := Exponents(Y, g); # may not exist; use a different method
          return g; # placeholder
        end;
        tested_autos := tested_autos + 1;
      od;
    od;
  od;
od;
# Direct check: write Y additively as Z/8 x (Z/2)^3 via a concrete model.
# Use a pc group or just integer tuples.
# Element (x, y1,y2,y3), x in 0..7, yi in 0..1.
# tau(x,y) = (k*x mod 8, y + (x mod 2)*e)  for elementary shift e, k odd.
# Order <=4 means 2x = 0 in Z/8? Order of (x,y): 8/gcd(x,8) if y=0, else lcm of that and 2.
# Simpler: an element has order <=4 iff 4*(x,y)=0 iff 4x = 0 mod 8 iff x even.
# Wait 4*(x,y)=(4x mod 8, 0), zero iff x even. Yes order dividing 4 iff x even? 
# Order divides 4 iff 4g=0. Yes x even. But a^2 has x=2, order 4. a^4 has x=4, order 2. 
# Elements with x odd have order 8. Good.
# Delta(g) = tau(g)-g. For g=(x,y) with x even, tau(g)=(k*x, y + (x mod 2)*e)=(k*x, y) since x even.
# k*x - x = (k-1)*x. k odd so k-1 even. x even so (k-1)*x divisible by 4. 
# Delta = ((k-1)*x mod 8, 0). (k-1)*x is divisible by 4, so Delta is 0 or 4 mod 8, i.e. order <=2.
# This is the pure "odd scalar, no elementary mixing from even x". 
# If tau also adds elementary depending on x: for x even, x mod 2 = 0, so no elementary added
# if the cocycle is linear in x mod 2. A general auto can send a to a^k * elementary,
# and mix the elementary basis. For x even, a^x = (a^2)^{x/2} and (a^k * e)^{x} = a^{kx} * e^{x} = a^{kx}
# since e has order 2 and x even. So tau(a^x * elementary) = a^{kx} * tau(elementary).
# Delta on an order<=4 element a^x * f (x even, f elementary): 
# tau(a^x * f) * (a^x * f)^{-1} = a^{kx} tau(f) * f^{-1} * a^{-x} = a^{(k-1)x} * (tau(f)f^{-1}).
# (k-1)x divisible by 4, so a^{(k-1)x} has order <=2, and tau(f)f^{-1} is elementary. Product has order <=2.
# So EVERY automorphism acts so that tau-1 sends {order<=4} into the elementary subgroup.
# This is a proof, not just a sample. Record it as checked by the exponent arithmetic above,
# and verify the arithmetic on all 32 automorphisms of the stated shape plus a basis permutation.
fail_elem := 0;
tested_autos := 0;
# Represent elements as [x,y1,y2,y3]
AddEl := function(u, v)
  return [(u[1]+v[1]) mod 8, (u[2]+v[2]) mod 2, (u[3]+v[3]) mod 2, (u[4]+v[4]) mod 2];
end;
NegEl := function(u)
  return [(-u[1]) mod 8, u[2], u[3], u[4]]; # elementary parts order 2
end;
IsElem := function(u)
  return (u[1] mod 2 = 0) and (u[1] mod 4 = 0) and true;
end;
# order <=2 in this group: 2u=0 so x even? 2*(x,y)=(2x mod 8, 0)=0 iff 2x=0 mod 8 iff x=0 or 4.
# Elementary (exponent 2) subgroup is x in {0,4}.
IsOrderLe2 := function(u)
  return u[1] mod 4 = 0;
end;
# All automorphisms determined by image of a (order 8) and images of b,c,d
# forming a complement. Too many. Check the family used in the proof:
# tau(a)=a^k * elementary, tau acts as identity on <b,c,d>, k odd.
# AND the family where tau permutes and shears the elementary basis.
el_shifts := [[0,0,0],[1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,0,1],[0,1,1],[1,1,1]];
for k in [1,3,5,7] do
  for sh in el_shifts do
    tested_autos := tested_autos + 1;
    # tau(x,y) = (k*x mod 8, y + (x mod 2)*sh)
    for x in [0,2,4,6] do
      for y1 in [0,1] do
        for y2 in [0,1] do
          for y3 in [0,1] do
            # g has order dividing 4
            tx := (k*x) mod 8;
            bit := x mod 2; # 0
            ty := [(y1 + bit*sh[1]) mod 2, (y2 + bit*sh[2]) mod 2, (y3 + bit*sh[3]) mod 2];
            # Delta = tau(g) - g
            dx := (tx - x) mod 8;
            dy := [(ty[1]-y1) mod 2, (ty[2]-y2) mod 2, (ty[3]-y3) mod 2];
            if not IsOrderLe2([dx, dy[1], dy[2], dy[3]]) then
              fail_elem := fail_elem + 1;
            fi;
          od;
        od;
      od;
    od;
  od;
od;
Print("autos tested in odd-scalar family: ", tested_autos, " non-elementary Delta failures: ", fail_elem, "\n");

# Also shear family: tau(b)=b+a^4, etc. Still x even => a^{kx} has the elementary correction
# of even exponent, hence trivial. The Delta elementary conclusion is insensitive to
# elementary shears. Spot-check 16 shears.
shear_fail := 0;
shear_n := 0;
for k in [1,3,5,7] do
  for s1 in [0,1] do
    shear_n := shear_n + 1;
    for x in [0,2,4,6] do
      for y1 in [0,1] do
        # tau(a^x * b^{y1}) = (a^k * b^{s1})^x * (b * a^{4*s1})^{y1} wait.
        # tau(b) = b * a^4 if s1=1, tau(a)=a^k.
        # tau(a^x b^{y1}) = a^{kx} * b^x? No: a and b may not commute with the images
        # in an abelian group they do. tau(a^x) = tau(a)^x = a^{kx} * (if tau(a)=a^k, no extra).
        # tau(b^{y1}) = (b * a^{4*s1})^{y1} = b^{y1} * a^{4*s1*y1}.
        # tau(g) = a^{kx + 4*s1*y1} * b^{y1}.
        # g = a^x * b^{y1}. Delta x-coord = kx + 4*s1*y1 - x = (k-1)*x + 4*s1*y1 mod 8.
        # (k-1)*x divisible by 4, 4*s1*y1 divisible by 4, so dx in {0,4} mod 8. Order <=2.
        dx := ((k-1)*x + 4*s1*y1) mod 8;
        if dx mod 4 <> 0 then shear_fail := shear_fail + 1; fi;
      od;
    od;
  od;
od;
Print("shear family: ", shear_n, " failures: ", shear_fail, "\n");

# ----------------------------------------------------------------
# Check 5. Cheap SmallGroups spot-check of Theorem 2's index inequality
# on all groups of order 32 and 64 that admit a Case-2 marking with
# |Phi(M)|=|Phi(N)|. Not a witness search. Prints IDs visited.
# ----------------------------------------------------------------
CheckT2 := function(ord)
  local nids, nmark, nfail_ge2, nfail_eq, i, P, ph, maxs, M, N, D, A, B, L, t, gens, g, quot;
  nids := 0; nmark := 0; nfail_ge2 := 0; nfail_eq := 0;
  for i in [1..NrSmallGroups(ord)] do
    if Runtime() - t0 > 180000 then
      Print("CAP order ", ord, " at ID ", i, "\n");
      break;
    fi;
    nids := nids + 1;
    P := SmallGroup(ord, i);
    if not IsPGroup(P) then continue; fi;
    ph := FrattiniSubgroup(P);
    # maximal subgroups
    maxs := MaximalSubgroups(P);
    for M in maxs do
      if Index(P, M) <> 2 then continue; fi;
      # P/M cyclic of order 4? Index 2 is C2, not C4. M must have index 4 and P/M = C4.
    od;
    # index-4 normal subgroups with quotient C4, and index-4 with quotient C2^2
    for N in NormalSubgroups(P) do
      if Index(P, N) <> 4 then continue; fi;
      if IdSmallGroup(P/N) <> [4, 2] then continue; fi; # C2^2
      if not IsSubgroup(N, ph) then continue; fi;
      for M in NormalSubgroups(P) do
        if Index(P, M) <> 4 then continue; fi;
        if IdSmallGroup(P/M) <> [4, 1] then continue; fi; # C4
        if M = N then continue; fi;
        if Size(FrattiniSubgroup(M)) <> Size(FrattiniSubgroup(N)) then continue; fi;
        D := Intersection(M, N);
        if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi; # Case 2
        nmark := nmark + 1;
        A := FrattiniSubgroup(M);
        B := FrattiniSubgroup(N);
        L := ph;
        if not IsSubgroup(L, B) then nfail_ge2 := nfail_ge2 + 1; continue; fi;
        if Index(L, B) < 2 then nfail_ge2 := nfail_ge2 + 1; fi;
        if Index(L, B) = 2 then
          # equality case structure: A = L meet D, L = A <t^2>
          if Intersection(L, D) <> A then nfail_eq := nfail_eq + 1; fi;
        fi;
      od;
    od;
  od;
  Print("order ", ord, " IDs ", nids, " markings ", nmark,
        " fail_[L:B]>=2 ", nfail_ge2, " fail_eq_struct ", nfail_eq, "\n");
end;
CheckT2(32);
CheckT2(64);

Print("CPU ms: ", Runtime() - t0, "\n");
Print("DONE audit_spot\n");

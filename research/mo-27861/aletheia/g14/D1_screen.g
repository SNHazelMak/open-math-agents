# D1_screen.g -- mechanical screen for revised claim D1.
# Consequences only: formula, centre orders, divisibility from (c)2,
# |Aut| bound through 64, member elimination 8..128, dual faithfulness,
# nilpotence boundary, hypercentre cancellation, Q=1 ingredients.
# Prints SCREEN PASS or SCREEN FAIL.
SizeScreen([200,40]);;
OnBreak := function() QuitGap(1); end;;
fail_reason := "";;
Fail := function(s)
  if fail_reason = "" then fail_reason := s; fi;
  Print("FAIL: ", s, "\n");
end;;

FA := function(N, inv)
  local Z, iso, Bp, parts, D, gens, auts, hom, j, g, mk;
  Z := Centre(N);
  iso := IsomorphismPermGroup(AutomorphismGroup(N));
  Bp := Image(iso);
  parts := Filtered(List(inv, n -> Subgroup(Z, Filtered(AsList(Z), z -> IsOne(z^n)))),
                         P -> Size(P) > 1);
  if parts = [] then return rec(Y := Bp, triv := true); fi;
  D := DirectProduct(parts);
  gens := [];
  for j in [1..Length(parts)] do
    for g in GeneratorsOfGroup(parts[j]) do Add(gens, [j, g]); od;
  od;
  mk := function(a)
    return GroupHomomorphismByImages(D, D,
      List(gens, x -> Image(Embedding(D, x[1]), x[2])),
      List(gens, x -> Image(Embedding(D, x[1]), Image(a, x[2]))));
  end;
  auts := List(GeneratorsOfGroup(Bp), b -> mk(PreImagesRepresentative(iso, b)));
  if auts = [] then
    return rec(Y := D, triv := false, M := D, B := Bp, iso := iso, Z := Z);
  fi;
  hom := GroupHomomorphismByImages(Bp, Group(auts), GeneratorsOfGroup(Bp), auts);
  return rec(Y := SemidirectProduct(Bp, hom, D), triv := false, M := D, B := Bp, iso := iso, Z := Z);
end;;

Hol := function(q)
  return Group(PermList(Concatenation([2..q], [1])),
               PermList(List([0..q-1], x -> (x * PrimitiveRootMod(q)) mod q + 1)));
end;;

IsTwoGroupOrder := function(a)
  if a = 1 then return true; fi;
  return 2 ^ LogInt(a, 2) = a;
end;;

HypSize := function(G)
  local n, z, Q, guard;
  n := 1;
  Q := G;
  guard := 0;
  while true do
    z := Size(Centre(Q));
    if z = 1 then return n; fi;
    if z = Size(Q) then return n * z; fi;
    n := n * z;
    Q := Image(NaturalHomomorphismByNormalSubgroup(Q, Centre(Q)));
    guard := guard + 1;
    if guard > 20 then return -1; fi;
  od;
end;;

# Kernel index of Aut(A) acting on Hom(A, C_m).
DualIndex := function(inv, m)
  local A, gens, B, C, tuples, dual, perms, g, q, image;
  A := AbelianGroup(IsPermGroup, inv);
  gens := GeneratorsOfGroup(A);
  if Product(List(gens, Order)) <> Size(A) then return -1; fi;
  B := AutomorphismGroup(A);
  if Size(B) = 1 then return 1; fi;
  C := CyclicGroup(m);
  tuples := Cartesian(List(gens, x -> Filtered(AsList(C), c -> IsOne(c ^ Order(x)))));
  dual := List(tuples, t -> GroupHomomorphismByImages(A, C, gens, t));
  perms := [];
  for g in GeneratorsOfGroup(B) do
    q := List(dual, f -> Position(tuples, List(gens, x -> Image(f, Image(g, x)))));
    if fail in q then return -2; fi;
    Add(perms, PermList(q));
  od;
  image := Group(perms);
  return Size(B) / Size(image);
end;;

W2exp := function(N, AN)
  local Om, fixed;
  Om := Omega(Centre(N), 2, 1);
  fixed := Filtered(AsList(Centre(AN)), a -> ForAll(GeneratorsOfGroup(Om), z -> Image(a, z) = z));
  if fixed = [] then return 0; fi;
  return Maximum(List(fixed, Order));
end;;

Passes := function(N)
  local Z, AN;
  if IsCyclic(N) then return false; fi;
  Z := Centre(N);
  if IsCyclic(Z) or Exponent(Z) < 4 then return false; fi;
  AN := AutomorphismGroup(N);
  if not (Size(AN) = 1 or (IsPGroup(AN) and PrimePGroup(AN) = 2)) then return false; fi;
  return W2exp(N, AN) >= Exponent(Z);
end;;

t0 := Runtime();;

# (1) formula
nt := 0;;
for K in [SymmetricGroup(3), SymmetricGroup(4), Hol(5), Hol(7)] do
  inv := AbelianInvariants(K);
  for N in [SmallGroup(2,1), SmallGroup(4,1), SmallGroup(4,2), SmallGroup(8,3), SmallGroup(8,4),
            SmallGroup(8,2), SmallGroup(3,1), SmallGroup(6,2), SmallGroup(12,2), SmallGroup(9,2)] do
    R := DirectProduct(K, FA(N, inv).Y);
    if Size(R) > 2000 or Size(R) in [512, 1024, 1536] then continue; fi;
    AG := Image(IsomorphismPermGroup(AutomorphismGroup(DirectProduct(K, N))));
    nt := nt + 1;
    if Size(AG) <> Size(R) or IdGroup(AG) <> IdGroup(R) then
      Fail(Concatenation("formula ", String(IdGroup(K)), String(IdGroup(N))));
    fi;
    # untwisted prime: Hom from a 2-group A into an odd p-group is trivial
    if IsPGroup(N) and PrimePGroup(N) <> 2 and IsTwoGroupOrder(Size(AbelianGroup(inv))) then
      if Size(FA(N, inv).Y) <> Size(AutomorphismGroup(N)) then
        Fail(Concatenation("untwisted ", String(IdGroup(N))));
      fi;
    fi;
  od;
od;
Print("(1) formula tests: ", nt, "  t=", QuoInt(Runtime() - t0, 1000), "s\n");
if nt < 30 then Fail("too few formula tests"); fi;

# (2) centre formula, orders only
nc := 0;;
for inv in [[2], [4], [2, 4], [2, 2]] do
  m := Lcm(inv);
  for n in [4, 8, 16] do
    for i in [1..NrSmallGroups(n)] do
      r := FA(SmallGroup(n, i), inv);
      if r.triv then continue; fi;
      Y := r.Y;
      Zm := Filtered(AsList(r.Z), z -> IsOne(z ^ m));
      Wm := Filtered(AsList(Centre(r.B)),
                     b -> ForAll(Zm, z -> Image(PreImagesRepresentative(r.iso, b), z) = z));
      if Size(r.B) = 1 then
        MB := AsList(r.M);
      else
        MB := Filtered(AsList(r.M),
                       u -> ForAll(GeneratorsOfGroup(r.B),
                                   b -> Image(Embedding(Y, 2), u) ^ Image(Embedding(Y, 1), b)
                                        = Image(Embedding(Y, 2), u)));
      fi;
      nc := nc + 1;
      if Size(Centre(Y)) <> Length(MB) * Length(Wm) then
        Fail(Concatenation("centre ", String([inv, n, i])));
      fi;
    od;
  od;
od;
Print("(2) centre-formula tests: ", nc, "  t=", QuoInt(Runtime() - t0, 1000), "s\n");
if nc < 80 then Fail("too few centre tests"); fi;

# (3) divisibility consequence of the embedding, not the embedding itself
n3 := 0;;
n3skip := 0;;
for inv in [[2, 2], [4, 4]] do
  for n in [8, 16, 32] do
    for i in [1..NrSmallGroups(n)] do
      N := SmallGroup(n, i);
      if IsCyclic(N) or Exponent(Centre(N)) < Lcm(inv) then continue; fi;
      if not IsPGroup(AutomorphismGroup(N)) then continue; fi;
      Y := Image(IsomorphismPcGroup(FA(N, inv).Y));
      if Size(Y) > 2 ^ 12 then
        n3skip := n3skip + 1;
        continue;
      fi;
      n3 := n3 + 1;
      if Size(AutomorphismGroup(Y)) mod 3 <> 0 then
        Fail(Concatenation("no 3 in Aut F_A(N) ", String([inv, n, i])));
      fi;
    od;
  od;
od;
Print("(3) divisibility pairs: ", n3, " skipped>|F|>4096: ", n3skip,
      "  t=", QuoInt(Runtime() - t0, 1000), "s\n");
if n3 < 5 then Fail("too few (3) tests"); fi;

# (4) |Aut N| >= |N| through order 64
for n in [4, 8, 16, 32, 64] do
  for i in [1..NrSmallGroups(n)] do
    N := SmallGroup(n, i);
    if not IsCyclic(N) and Size(AutomorphismGroup(N)) < n then
      Fail(Concatenation("|Aut|<|N| ", String([n, i])));
    fi;
  od;
od;
Print("(4) |Aut N| >= |N| for noncyclic 2-groups <= 64  t=", QuoInt(Runtime() - t0, 1000), "s\n");

# (5) member filter, now including order 8
surv := [];;
pre := [];;
for n in [8, 16, 32, 64, 128] do
  for i in [1..NrSmallGroups(n)] do
    N := SmallGroup(n, i);
    if IsCyclic(N) or IsCyclic(Centre(N)) or Exponent(Centre(N)) < 4 then continue; fi;
    AN := AutomorphismGroup(N);
    if not (Size(AN) = 1 or (IsPGroup(AN) and PrimePGroup(AN) = 2)) then continue; fi;
    Add(pre, [n, i]);
    if W2exp(N, AN) >= Exponent(Centre(N)) then Add(surv, [n, i]); fi;
  od;
od;
Print("(5) pre-W2 candidates: ", Length(pre), " survivors: ", surv,
      "  t=", QuoInt(Runtime() - t0, 1000), "s\n");
if ForAny(surv, x -> x[1] < 128) then Fail("survivor below 128"); fi;
if Length(surv) <> 11 then Fail("unexpected number of order-128 survivors"); fi;
if surv <> [[128,45],[128,46],[128,47],[128,54],[128,55],[128,62],[128,70],[128,107],[128,109],[128,841],[128,846]] then
  Fail("unexpected survivor ids");
fi;
# order 8 pre-W2 candidate is C4 x C2 and must fail the filter
if not [8, 2] in pre then Fail("missing C4xC2 pre-candidate"); fi;
for x in surv do
  N := SmallGroup(x[1], x[2]);
  if Exponent(Centre(N)) <> 4 or AbelianInvariants(Centre(N)) <> [2, 4] then
    Fail("survivor with Z not C2xC4");
  fi;
  Y := Image(IsomorphismPcGroup(FA(N, [2]).Y));
  if Exponent(Centre(Y)) = Exponent(Centre(N)) and Passes(Y) then
    Fail(Concatenation("successor survives ", String(x)));
  fi;
od;
Print("(5) all order-128 survivors killed at the successor  t=", QuoInt(Runtime() - t0, 1000), "s\n");

# (6) dual faithfulness and elementary-divisor orders
for inv in [[2], [2, 2], [2, 4], [4, 4], [2, 2, 2], [2, 4, 8], [4, 8], [8, 8]] do
  idx := DualIndex(inv, Lcm(inv));
  if idx <> 1 then Fail(Concatenation("nonfaithful dual ", String(inv))); fi;
  if Lcm(inv) > 2 then
    idx := DualIndex(inv, 2);
    if idx <= 1 then Fail(Concatenation("expected kernel ", String(inv))); fi;
  fi;
od;
for inv in [[2, 2], [4, 4], [2, 2, 4], [8, 8]] do
  if IsTwoGroupOrder(Size(AutomorphismGroup(AbelianGroup(inv)))) then
    Fail(Concatenation("repeated divisors gave a 2-group ", String(inv)));
  fi;
od;
for inv in [[2], [4], [2, 4], [2, 4, 8], [4, 8], [8]] do
  if not IsTwoGroupOrder(Size(AutomorphismGroup(AbelianGroup(inv)))) then
    Fail(Concatenation("distinct divisors not a 2-group ", String(inv)));
  fi;
od;
Print("(6) dual faithfulness and elementary divisors  t=", QuoInt(Runtime() - t0, 1000), "s\n");

# (7) nilpotence boundary: S4 x V4
S := SmallGroup(24, 12);
if Size(S) <> 24 or Size(Centre(S)) <> 1 or Size(DerivedSubgroup(S)) <> 12 or IsNilpotent(S) then
  Fail("SmallGroup(24,12) is not S4");
fi;
if Size(AutomorphismGroup(S)) <> 24 then Fail("S4 not complete"); fi;
V := SmallGroup(4, 2);
if Size(V) <> 4 or IsCyclic(V) then Fail("V4"); fi;
A1 := AutomorphismGroup(DirectProduct(S, V));
SS := DirectProduct(S, S);
if Size(A1) <> Size(SS) or IdGroup(A1) <> IdGroup(SS) then Fail("level 1 is not S4 x S4"); fi;
A2 := AutomorphismGroup(Image(IsomorphismPcGroup(A1)));
mins := SortedList(List(MinimalNormalSubgroups(A2), Size));
if Size(A2) <> 1152 or mins <> [16] then
  Fail(Concatenation("level 2 ", String(Size(A2)), " ", String(mins)));
fi;
if Length(MinimalNormalSubgroups(SS)) < 2 then Fail("S4 x S4 has too few minimal normals"); fi;
if IsNilpotent(FA(V, [2]).Y) then Fail("F_A(V4) unexpectedly nilpotent"); fi;
Print("(7) boundary: |Aut^2|=", Size(A2), " minimal normals ", mins,
      "  t=", QuoInt(Runtime() - t0, 1000), "s\n");

# (8) hypercentre identity for arbitrary second factor
if HypSize(SmallGroup(6, 1)) <> 1 then Fail("HypSize S3"); fi;
if HypSize(SmallGroup(8, 3)) <> 8 then Fail("HypSize D8"); fi;
sl := First([1..NrSmallGroups(24)], i ->
            Size(Centre(SmallGroup(24, i))) = 2 and
            Size(DerivedSubgroup(SmallGroup(24, i))) = 8 and
            not IsNilpotent(SmallGroup(24, i)));
if sl = fail then Fail("SL(2,3) not found"); fi;
SLgrp := SmallGroup(24, sl);
if HypSize(SLgrp) <> 2 then Fail("HypSize SL(2,3)"); fi;
K3 := SmallGroup(6, 1);
nil12 := First([1..NrSmallGroups(12)], i -> IsNilpotent(SmallGroup(12, i)));
non12 := First([1..NrSmallGroups(12)], i -> not IsNilpotent(SmallGroup(12, i)));
if nil12 = fail or non12 = fail then Fail("order 12 split"); fi;
Nnil := SmallGroup(12, nil12);
Nnon := SmallGroup(12, non12);
if HypSize(DirectProduct(K3, Nnon)) <> HypSize(K3) * HypSize(Nnon) then
  Fail("HypSize product non-nilpotent");
fi;
if HypSize(DirectProduct(K3, SLgrp)) <> HypSize(SLgrp) then Fail("HypSize product SL"); fi;
if HypSize(Nnil) = HypSize(Nnon) then Fail("order-12 hypercentres accidentally equal"); fi;
if IdGroup(DirectProduct(K3, Nnil)) = IdGroup(DirectProduct(K3, Nnon)) then
  Fail("cancellation failed on order 72");
fi;
nil24 := First([1..NrSmallGroups(24)], i -> IsNilpotent(SmallGroup(24, i)));
if IdGroup(DirectProduct(K3, SmallGroup(24, nil24))) = IdGroup(DirectProduct(K3, SLgrp)) then
  Fail("cancellation failed on order 144");
fi;
Print("(8) hypercentre cancellation  t=", QuoInt(Runtime() - t0, 1000), "s\n");

# (9) ordinary-branch ingredients: D8 is constant; M11 realises Q=1; F_1 = Aut
D := SmallGroup(8, 3);
if IdGroup(AutomorphismGroup(D)) <> IdGroup(D) then Fail("D8 is not a fixed point"); fi;
for P in [SmallGroup(8, 3), SmallGroup(16, 3), SmallGroup(9, 2), SmallGroup(3, 1)] do
  if Size(FA(P, []).Y) <> Size(AutomorphismGroup(P)) then Fail("F_1 is not Aut"); fi;
od;
M := MathieuGroup(11);
if Size(M) <> 7920 or Size(Centre(M)) <> 1 or Size(DerivedSubgroup(M)) <> Size(M) then
  Fail("M11 not perfect centreless");
fi;
if Size(AutomorphismGroup(M)) <> Size(M) then Fail("M11 not complete"); fi;
Print("(9) D8 fixed, F_1=Aut, M11 complete perfect  t=", QuoInt(Runtime() - t0, 1000), "s\n");

if fail_reason = "" then
  Print("SCREEN PASS\n");
else
  Print("SCREEN FAIL ", fail_reason, "\n");
fi;
QUIT;

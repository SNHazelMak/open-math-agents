# P2 mechanical screen (self-contained; GAP 4.16; target runtime < 10 min).
# Tests the computable consequences of P2 (see P2_gen.md):
#  (L)  for every finite group G with Z2(G) > Z(G):
#         X := {a in Aut G : a trivial on G/Z and on Z} has |X| = |Hom(G/ZG',Z)|,
#         |X cap Inn G| = |Z2:Z|, |Z2:Z| <= |Hom(G/ZG', Z cap G')|  (explicit, small orders)
#  (H)  hypothesis H2: |Out G| <= |Z| and (|Out G| = |Z|  =>  |Z(Aut G)| <= |Z|)
#       implies |Hom(G/ZG',Z)| < |Z| |Z2:Z|                         (any finite G with Z2 > Z)
#  (T)  p-group G with H2, Omega1(Z) <= Phi, d r > n  =>  log|B1:Z| >= d r - n + 1
#  (C)  p-group G with Z cyclic: |Z2:Z| = |G : C_G(Z2)|
#  (E)  p-groups with LE (local extremal conditions) are nonabelian, class >= 3, |Z| >= p^2,
#       and satisfy (H) strictly
#  (A)  abelian p-groups: Aut is a p-group and |Aut| <= |P| only for p = 2 and C_{2^a} x C_2;
#       Aut(C4 x C2) = D8; for a >= 3 Aut(C_{2^a} x C_2) has class 2, noncyclic centre,
#       and |Aut Aut| > |Aut|.  Aut(M_a) has class 2 and noncyclic centre.
SizeScreen([200,100]);;
P2failed := false;; P2reason := "";;
P2Fail := function(s) if not P2failed then P2failed := true; P2reason := s; fi; end;;
P2Hom := function(l1, l2) local a, b, s; s := 1;
  for a in l1 do for b in l2 do s := s*Gcd(a,b); od; od; return s; end;;
P2Data := function(G)
  local Z, h, Z2, N, W, D;
  Z := Centre(G);
  h := NaturalHomomorphismByNormalSubgroup(G, Z);
  Z2 := PreImage(h, Centre(Image(h)));
  D := DerivedSubgroup(G);
  N := ClosureGroup(Z, D);
  W := AbelianInvariants(FactorGroup(G, N));
  return rec(Z := Z, Z2 := Z2, D := D, W := W,
    hom := P2Hom(W, AbelianInvariants(Z)),
    homD := P2Hom(W, AbelianInvariants(Intersection(Z, D))),
    u := Size(Z2)/Size(Z));
end;;
P2X := function(G, A, Z)
  local X, g, z;
  X := A;
  for g in GeneratorsOfGroup(G) do
    X := Stabilizer(X, Set(List(AsList(Z), z -> z*g)), OnSets);
  od;
  for z in GeneratorsOfGroup(Z) do X := Stabilizer(X, z, OnPoints); od;
  return X;
end;;
P2Stats := rec(L := 0, H := 0, T := 0, C := 0, E := 0, M := 0, K2 := 0, Aut := 0);;

# ---------- (L) and (H) on all groups of small order --------------------------------------
P2General := function(nmax, xmax)
  local n, i, G, d, A, out, X, I, ZA;
  for n in [2..nmax] do
    for i in [1..NrSmallGroups(n)] do
      G := SmallGroup(n, i);
      if IsAbelian(G) then continue; fi;
      d := P2Data(G);
      if d.u = 1 then continue; fi;
      if d.u > d.homD then P2Fail(Concatenation("L-embed ", String([n,i]))); fi;
      A := AutomorphismGroup(G); P2Stats.Aut := P2Stats.Aut + 1;
      out := Size(A)*Size(d.Z)/n;
      if n <= xmax then
        X := P2X(G, A, d.Z);
        I := InnerAutomorphismsAutomorphismGroup(A);
        P2Stats.L := P2Stats.L + 1;
        if Size(X) <> d.hom then P2Fail(Concatenation("L-size ", String([n,i]))); fi;
        if Size(Intersection(X, I)) <> d.u then P2Fail(Concatenation("L-inner ", String([n,i]))); fi;
        if not IsAbelian(X) or not IsNormal(A, X) then P2Fail(Concatenation("L-normal ", String([n,i]))); fi;
      fi;
      if out < Size(d.Z) or (out = Size(d.Z) and Size(Centre(A)) <= Size(d.Z)) then
        P2Stats.H := P2Stats.H + 1;
        if not d.hom < Size(d.Z)*d.u then P2Fail(Concatenation("H ", String([n,i]))); fi;
      fi;
    od;
  od;
end;;

# ---------- p-group part: (H), (T), (C), (E) -------------------------------------------------
P2PGroups := function(p, kmax)
  local k, n, i, G, d, A, out, H2, ZA, AA, LE, R, Phi, r, nn, dd, B1, u1, X, I, C,
        cl, big, mu, c2, K, x;
  for k in [3..kmax] do
    n := p^k;
    for i in [1..NrSmallGroups(n)] do
      G := SmallGroup(n, i);
      if IsAbelian(G) then continue; fi;
      d := P2Data(G);
      if d.u > d.homD then P2Fail(Concatenation("L-embed ", String([n,i]))); fi;
      if IsCyclic(d.Z) then
        C := Centralizer(G, d.Z2); P2Stats.C := P2Stats.C + 1;
        if d.u <> Index(G, C) then P2Fail(Concatenation("C ", String([n,i]))); fi;
      fi;
      # |X Inn| = |G/Z| hom / u <= |Aut G|; if it exceeds |G| then |Out| > |Z| and H2 fails.
      cl := NilpotencyClassOfGroup(G);
      big := (n/Size(d.Z))*d.hom/d.u > n;
      mu := Size(d.Z) = p and cl >= 3 and k <= 6;
      c2 := cl = 2 and k <= 5;
      if big and not mu and not c2 then continue; fi;
      A := AutomorphismGroup(G); P2Stats.Aut := P2Stats.Aut + 1;
      if big and Size(A) <= n then P2Fail(Concatenation("prefilter ", String([n,i]))); fi;
      if mu then
        # Mueller: some non-inner automorphism acts trivially on G/Phi(G)
        Phi := FrattiniSubgroup(G);
        K := A;
        for x in GeneratorsOfGroup(G) do
          K := Stabilizer(K, Set(List(AsList(Phi), y -> x*y)), OnSets);
        od;
        I := InnerAutomorphismsAutomorphismGroup(A);
        P2Stats.M := P2Stats.M + 1;
        if IsSubgroup(I, K) then P2Fail(Concatenation("Mueller ", String([n,i]))); fi;
      fi;
      if c2 then
        P2Stats.K2 := P2Stats.K2 + 1;
        if Size(A) <= n and not (IdGroup(G) = [8,3] or
            (p = 2 and IsCyclic(d.Z) and Exponent(G) = n/2)) then
          P2Fail(Concatenation("class2 ", String([n,i])));
        fi;
      fi;
      if big then continue; fi;
      X := P2X(G, A, d.Z);
      if Size(X) <> d.hom then P2Fail(Concatenation("L-size ", String([n,i]))); fi;
      out := Size(A)*Size(d.Z)/n;
      H2 := out < Size(d.Z);
      if out = Size(d.Z) then ZA := Centre(A); H2 := Size(ZA) <= Size(d.Z); fi;
      if not H2 then continue; fi;
      P2Stats.H := P2Stats.H + 1;
      if not d.hom < Size(d.Z)*d.u then P2Fail(Concatenation("H ", String([n,i]))); fi;
      R := Omega(d.Z, p, 1); Phi := FrattiniSubgroup(G);
      r := Length(AbelianInvariants(d.Z)); nn := LogInt(Size(d.Z), p);
      dd := Length(AbelianInvariants(G/Phi));
      if IsSubgroup(Phi, R) and dd*r > nn then
        P2Stats.T := P2Stats.T + 1;
        B1 := Filtered(AsList(d.Z2), b -> ForAll(GeneratorsOfGroup(G), x -> Comm(x,b) in R));
        u1 := LogInt(Length(B1)/Size(d.Z), p);
        if u1 < dd*r - nn + 1 then P2Fail(Concatenation("T ", String([n,i]))); fi;
      fi;
      # LE: Aut a p-group, |Aut| <= |G|, equality => Z(Aut) small and |Aut Aut| <= |G|, no D8.
      LE := Size(A) <= n and Size(A) = p^LogInt(Size(A), p) and IdGroup(G) <> [8,3];
      if LE and Size(A) = n then
        AA := AutomorphismGroup(Image(IsomorphismPermGroup(A)));
        LE := Size(ZA) <= Size(d.Z) and Size(AA) <= n and IdGroup(A) <> [8,3];
      fi;
      if LE then
        P2Stats.E := P2Stats.E + 1;
        if NilpotencyClassOfGroup(G) < 3 or Size(d.Z) < p^2 then
          P2Fail(Concatenation("E ", String([n,i])));
        fi;
      fi;
    od;
  od;
end;;

# ---------- (A) abelian groups and the class-two exceptions ------------------------------
P2Abelian := function()
  local p, k, part, G, A, ok, a, AA, M, KMAX;
  KMAX := []; KMAX[2] := 9; KMAX[3] := 5; KMAX[5] := 4;
  for p in [2,3,5] do
    for k in [1..KMAX[p]] do
      for part in Partitions(k) do
        G := AbelianGroup(List(part, e -> p^e));
        A := AutomorphismGroup(G);
        ok := Size(A) <= Size(G) and Size(A) = p^LogInt(Size(A), p) and not IsCyclic(G);
        if ok <> (p = 2 and Length(part) = 2 and part[2] = 1 and part[1] >= 2) then
          P2Fail(Concatenation("A-class ", String([p, part])));
        fi;
        if p > 2 and Size(A) = p^LogInt(Size(A), p) then P2Fail("A-odd"); fi;
      od;
    od;
  od;
  for a in [2..7] do
    G := AbelianGroup([2^a, 2]);
    A := Image(IsomorphismPermGroup(AutomorphismGroup(G)));
    if a = 2 then
      if IdGroup(A) <> [8,3] then P2Fail("A-D8"); fi;
    else
      AA := AutomorphismGroup(A);
      if NilpotencyClassOfGroup(A) <> 2 or IsCyclic(Centre(A)) or Size(AA) <= Size(A) then
        P2Fail(Concatenation("A-a ", String(a)));
      fi;
    fi;
  od;
  for a in [2..6] do
    # M_a = < x, y | x^(2^(a+1)) = y^2 = 1, x^y = x^(1+2^a) >
    M := (
      Group(PermList(Concatenation([2..2^(a+1)],[1])),
            PermList(List([0..2^(a+1)-1], j -> (j*(1+2^a)) mod 2^(a+1) + 1))));
    A := Image(IsomorphismPermGroup(AutomorphismGroup(M)));
    if Size(A) <> Size(M) or NilpotencyClassOfGroup(A) <> 2 or IsCyclic(Centre(A)) or Size(AutomorphismGroup(A)) <= Size(A) then
      P2Fail(Concatenation("A-Ma ", String(a)));
    fi;
  od;
end;;

P2t := Runtime();;
P2Abelian();
Print("abelian part done ", Runtime()-P2t, " ms\n");
P2General(100, 64);
Print("general part done ", Runtime()-P2t, " ms ", P2Stats, "\n");
P2PGroups(2, 6); Print("2: ", Runtime()-P2t, "\n");
P2PGroups(3, 6); Print("3: ", Runtime()-P2t, "\n");
P2PGroups(5, 4);
P2PGroups(7, 4); Print("5,7: ", Runtime()-P2t, "\n");
Print("p-group part done ", Runtime()-P2t, " ms ", P2Stats, "\n");
if P2Stats.H = 0 or P2Stats.L = 0 or P2Stats.C = 0 or P2Stats.M = 0 or P2Stats.K2 = 0 or P2Stats.T = 0 then P2Fail("vacuous"); fi;
if P2failed then Print("SCREEN FAIL ", P2reason, "\n"); else Print("SCREEN PASS\n"); fi;
QUIT;

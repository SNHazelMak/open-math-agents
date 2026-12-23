# A5 probe: h_0 claim, C>M fixed-space dimension, small r>=2 census.
# No ScreenSelfTest (avoids extra Aut calls). Hard-coded finite loops only.
SetPrintFormattingStatus("*stdout*", false);;
LoadPackage("autpgrp");

LogP := function(n, p)
  if n = 1 then return 0; fi;
  return LogInt(n, p);
end;

Data := function(P, p)
  local Z, S, F, r, d;
  Z := Centre(P); S := Omega(Z, p, 1); F := FrattiniSubgroup(P);
  r := LogP(Size(S), p); d := LogP(Index(P, F), p);
  return [d, r, IsSubgroup(F, S), LogP(Size(Z), p), NilpotencyClassOfGroup(P)];
end;

# Fast elementary rank, abort at target.
RankAt := function(G, p, target)
  local best, visit;
  best := 0;
  visit := function(C)
    local E, cc, c, D;
    if LogP(Size(C), p) <= best then return; fi;
    E := Omega(Centre(C), p, 1);
    best := Maximum(best, LogP(Size(E), p));
    if best >= target or IsAbelian(C) then return; fi;
    cc := Filtered(ConjugacyClasses(C), c -> Size(c) > 1 and Order(Representative(c)) = p);
    for c in cc do
      if best >= target then return; fi;
      D := Centralizer(C, Representative(c));
      if LogP(Size(D), p) > best then visit(D); fi;
    od;
  end;
  visit(G);
  return best;
end;

# P-invariant characters M -> GF(p) killing S, as kernels (index p in M).
InvKernels := function(P, M, S, p)
  local outs, H;
  outs := [];
  for H in MaximalSubgroups(M) do
    if IsSubgroup(H, S) and IsNormal(P, H) then
      Add(outs, H);
    fi;
  od;
  return outs;
end;

CharExtends := function(P, M, L0, p)
  # lambda with ker = L0 extends to P iff L0 is the intersection of M with
  # the kernel of some hom P -> C_p, iff M/L0 is a direct summand of P/Phi
  # image, iff there is a maximal subgroup of P containing L0 but not M.
  local K;
  for K in MaximalSubgroups(P) do
    if IsSubgroup(K, L0) and not IsSubgroup(K, M) then
      return true;
    fi;
  od;
  return false;
end;

H1dim := function(P, M, L0, p)
  local z, G;
  # cohomology of P/M on L0. L0 is normal in P (we only call when it is).
  z := OneCocycles(P / L0, M / L0);
  # OneCocycles(G, N) for N normal? The verifier calls OneCocycles(P, M)
  # with M <= P. For the quotient action of P/M on L0, use the module
  # of the conjugation action via the quotient group.
  return fail;
end;

Print("PROBE START\n");

# --- Test the bare claim "lambda extends => h_0 = 1" on small groups. ---
TestH0 := function(n, p, lo, hi)
  local i, P, S, F, a, Ms, M, L0, z, h, ext, seen;
  seen := 0;
  for i in [lo .. hi] do
    P := SmallGroup(n, i);
    if IsAbelian(P) then continue; fi;
    S := Omega(Centre(P), p, 1);
    F := FrattiniSubgroup(P);
    if not IsSubgroup(F, S) then continue; fi;
    a := RankAt(P, p, 20);
    # normal elementary abelian subgroups of rank a that contain S
    for M in NormalSubgroups(P) do
      if Size(M) <> p ^ a or not IsElementaryAbelian(M) then continue; fi;
      if not IsSubgroup(M, S) then continue; fi;
      for L0 in InvKernels(P, M, S, p) do
        if not CharExtends(P, M, L0, p) then continue; fi;
        # H^1(P/M, L0): cocycles of the quotient on the module L0.
        # Build the action group Q = P/M and module L0.
        z := OneCocycles(P, L0);
        # This is H^1(P, L0), not H^1(P/M, L0). Use inflation comparison
        # via the quotient.
        h := CohomologyDimension(P / M, L0, 1, p);
        ext := true;
        seen := seen + 1;
        if h <> 1 then
          Print("H0-COUNTER ", [n, i], " a=", a, " |M|=", Size(M),
                " |L0|=", Size(L0), " h0=", h, " |P/M|=", Index(P, M), "\n");
          return true;
        fi;
      od;
    od;
  od;
  Print("H0 none in ", n, " ", [lo, hi], " checked-extending=", seen, "\n");
  return false;
end;

CohomologyDimension := function(Q, L0, deg, p)
  local act, mats, gens, g, m, pc, imgs, A, h;
  # Q = P/M acts on L0 by conjugation. Compute dim H^1 via OneCocycles
  # if L0 can be made a Q-module of a pc group. Use the GAP function
  # OneCocycles on a group that has L0 as a normal subgroup with quotient Q.
  # Fallback: if Q is small, solve cocycle equations directly.
  if Size(Q) > p ^ 4 then return -1; fi;
  pc := Pcgs(L0);
  gens := GeneratorsOfGroup(Q);
  # Represent Q-action on L0 by matrices via a transversal stored in Q!.
  # Q was constructed as P/M; elements of Q are cosets. Preimages act on L0.
  return DirectH1(Q, L0, p);
end;

DirectH1 := function(Q, L0, p)
  local pc, dim, gens, rels, ng, i, j, g, A, b, eq, vars, v, sol, nsol, ker, rankZ, rankB;
  # Solve 1-cocycle equations for a pc group Q acting on elementary L0.
  # Only for |Q| <= p^3 to stay fast. Use all elements.
  if not IsElementaryAbelian(L0) then return -2; fi;
  pc := Pcgs(L0);
  dim := Length(pc);
  # Map each element of Q to its action matrix on L0.
  # Action: lift of q conjugates L0. Q = P/M, so Representative(q) may fail
  # if Q is an abstract group. Require Q to carry a preimage function in Q!.
  if not IsBound(Q!.pre) then return -3; fi;
  gens := AsList(Q);
  # variables: one vector in k^dim per non-identity? per all elements, f(1)=0.
  # Too many variables if |Q| large. |Q|<=p^3, dim<=8: ok.
  return SolveH1(Q, L0, p, pc);
end;

SolveH1 := function(Q, L0, p, pc)
  local dim, elts, n, idx, Act, f, i, j, k, eq, row, rows, s, t, st, a, b, c, rank, Brows, m, x, pre, mat, e, basis;
  dim := Length(pc);
  elts := AsList(Q);
  n := Length(elts);
  idx := function(g)
    return Position(elts, g);
  end;
  pre := Q!.pre;
  Act := function(g, vec)
    local x, y, ex;
    # vec is an exponent vector; element = Product pc[i]^vec[i]
    x := One(L0);
    for i in [1 .. dim] do
      x := x * pc[i] ^ Int(vec[i]);
    od;
    y := pre(g) * x * pre(g) ^ -1;
    return ExponentsOfPcElement(pc, y);
  end;
  # cocycle f: Q -> k^dim, f(1)=0, f(st)=f(s)+s.f(t)
  # variables n*dim, but f(1)=0 fixed. Use a matrix of equations.
  rows := [];
  for s in elts do
    for t in elts do
      st := s * t;
      # equation: f(st) - f(s) - Act(s, f(t)) = 0
      row := ListWithIdenticalEntries(n * dim, Zero(GF(p)));
      for k in [1 .. dim] do
        row[(idx(st) - 1) * dim + k] := row[(idx(st) - 1) * dim + k] + One(GF(p));
        row[(idx(s) - 1) * dim + k] := row[(idx(s) - 1) * dim + k] - One(GF(p));
      od;
      # subtract Act(s) applied to the t-block
      for j in [1 .. dim] do
        e := ListWithIdenticalEntries(dim, Zero(GF(p)));
        e[j] := One(GF(p));
        a := Act(s, e); # image of basis vector j
        for k in [1 .. dim] do
          row[(idx(t) - 1) * dim + k] := row[(idx(t) - 1) * dim + k] - a[k] * One(GF(p));
        od;
      od;
      Add(rows, row);
    od;
  od;
  # force f(1)=0
  for k in [1 .. dim] do
    row := ListWithIdenticalEntries(n * dim, Zero(GF(p)));
    row[(idx(One(Q)) - 1) * dim + k] := One(GF(p));
    Add(rows, row);
  od;
  rank := RankMat(rows);
  # solution space dimension = n*dim - rank
  # principal cocycles: f_x(g) = g.x - x, x in L0, dim = dim - dim invariants
  Brows := [];
  for m in [1 .. dim] do
    e := ListWithIdenticalEntries(dim, Zero(GF(p)));
    e[m] := One(GF(p));
    row := ListWithIdenticalEntries(n * dim, Zero(GF(p)));
    for i in [1 .. n] do
      a := Act(elts[i], e);
      for k in [1 .. dim] do
        row[(i - 1) * dim + k] := a[k] * One(GF(p)) - e[k] * One(GF(p));
      od;
    od;
    Add(Brows, row);
  od;
  return (n * dim - rank) - RankMat(Brows); # this is dim H^1 if principals inject into Z^1
end;

# The principal map may have kernel the invariants, and image dimension
# dim L0 - dim L0^Q, and H^1 = Z^1 / B^1, so dim H^1 = dim Z^1 - (dim L0 - dim invariants).
# SolveH1 already subtracts RankMat(Brows) which is dim B^1. Good, if the
# rows of principals are the actual coboundaries. Kernel of principal map
# is invariants, so RankMat(Brows) = dim - dim invariants = dim B^1. Yes.

Print("helpers defined\n");

# Concrete search for h0 <> 1
HuntH0 := function(n, p, lo, hi)
  local i, P, S, a, M, L0, Q, hom, pre, h, found;
  found := 0;
  for i in [lo .. hi] do
    P := SmallGroup(n, i);
    if IsAbelian(P) then continue; fi;
    S := Omega(Centre(P), p, 1);
    a := RankAt(P, p, 12);
    for M in NormalSubgroups(P) do
      if not IsElementaryAbelian(M) or Size(M) <> p ^ a then continue; fi;
      if not IsSubgroup(M, S) then continue; fi;
      for L0 in InvKernels(P, M, S, p) do
        if not CharExtends(P, M, L0, p) then continue; fi;
        if Index(P, M) > p ^ 3 then continue; fi;
        hom := NaturalHomomorphismByNormalSubgroup(P, M);
        Q := Image(hom);
        Q!.pre := function(q) return PreImagesRepresentative(hom, q); end;
        h := SolveH1(Q, L0, p, Pcgs(L0));
        found := found + 1;
        Print("H0 ", [n, i], " a=", a, " |W|=", Size(Q), " rS=", LogP(Size(S), p),
              " h0=", h, "\n");
        if h <> 1 then
          Print("H0-COUNTEREXAMPLE ", [n, i], " h0=", h, "\n");
          return [n, i, h];
        fi;
      od;
    od;
  od;
  Print("H0-SCAN done ", n, " ", [lo, hi], " extending-pairs=", found, "\n");
  return fail;
end;

HuntH0(16, 2, 1, NrSmallGroups(16));
HuntH0(32, 2, 1, NrSmallGroups(32));
HuntH0(27, 3, 1, NrSmallGroups(27));
HuntH0(81, 3, 1, NrSmallGroups(81));
Print("PROBE DONE\n");
QUIT;

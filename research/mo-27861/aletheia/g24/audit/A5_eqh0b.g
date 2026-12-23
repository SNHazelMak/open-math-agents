# A5: h0 on known equality edges, with a correct module action.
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

# dim H^1(Q, L0) for |Q| small. Action via a homomorphism act: Q -> Aut(L0)
# given as a function q |-> permutation of the pc exponent vectors.
H1dim := function(Q, dimL, act, p)
  local elts, n, vars, eqs, i, j, k, q, r, qr, v, row, rhs, mat, sol, e;
  elts := AsList(Q);
  n := Length(elts);
  vars := n * dimL;
  eqs := [];
  for i in [1 .. n] do
    for j in [1 .. n] do
      q := elts[i]; r := elts[j]; qr := q * r;
      # c(q)+ q.c(r) - c(qr) = 0
      row := ListWithIdenticalEntries(vars, Zero(GF(p)));
      for k in [1 .. dimL] do
        row[(i - 1) * dimL + k] := One(GF(p));
        row[(Position(elts, qr) - 1) * dimL + k] :=
            row[(Position(elts, qr) - 1) * dimL + k] - One(GF(p));
      od;
      v := act(q); # dimL x dimL matrix
      for k in [1 .. dimL] do
        for e in [1 .. dimL] do
          row[(j - 1) * dimL + e] := row[(j - 1) * dimL + e] + v[k][e];
        od;
      od;
      # wait, (q.c)(basis e) = sum_k v[e][k] basis k if rows are images.
      Add(eqs, row);
    od;
  od;
  mat := NullspaceMat(TransposedMat(eqs * One(GF(p))));
  # NullspaceMat of the equation matrix: equations are rows.
  mat := NullspaceMat(eqs);
  return Length(mat) - dimL; # subtract coboundaries? NO: this is dim Z^1.
  # Return dim Z^1; caller subtracts coboundaries if needed.
end;

# Correct, simpler: return dim of solution space of cocycle equations = dim Z^1.
Z1dim := function(Q, pc, pre, p)
  local elts, dimL, n, eqs, i, j, k, e, q, r, qr, row, img, expv, L0;
  elts := AsList(Q);
  dimL := Length(pc);
  n := Length(elts);
  L0 := Group(pc);
  eqs := [];
  for i in [1 .. n] do
    for j in [1 .. n] do
      q := elts[i]; r := elts[j]; qr := q * r;
      for k in [1 .. dimL] do
        row := ListWithIdenticalEntries(n * dimL, Zero(GF(p)));
        row[(i - 1) * dimL + k] := One(GF(p));
        row[(Position(elts, qr) - 1) * dimL + k] :=
            row[(Position(elts, qr) - 1) * dimL + k] - One(GF(p));
        for e in [1 .. dimL] do
          img := pre(q) * pc[e] * pre(q) ^ -1;
          expv := ExponentsOfPcElement(pc, img);
          row[(j - 1) * dimL + e] := row[(j - 1) * dimL + e] + expv[k] * One(GF(p));
        od;
        Add(eqs, row);
      od;
    od;
  od;
  # NullspaceMat is the left nullspace; equations are rows, so transpose.
  return Length(NullspaceMat(TransposedMat(eqs)));
end;

B1dim := function(Q, pc, pre, p)
  # coboundaries c_m(q) = q.m * m^{-1}, m in L0. Dimension = dim L0 - dim invariants.
  local inv, m, ok, g;
  inv := 0;
  for m in AsList(Group(pc)) do
    ok := true;
    for g in GeneratorsOfGroup(Q) do
      if pre(g) * m * pre(g) ^ -1 <> m then ok := false; fi;
    od;
    if ok then inv := inv + 1; fi;
  od;
  return LogP(Size(Group(pc)), p) - LogP(inv, p);
end;

Check := function(n, i)
  local p, P, Cen, S, a, A, Y, b, M, L0, hom, Q, pre, ext, z1, b1, h, K, trivial;
  p := SmallestRootInt(n);
  P := SmallGroup(n, i);
  Cen := Centre(P); S := Omega(Cen, p, 1);
  a := RankAt(P, p, 20);
  A := AutomorphismGroupPGroup(P);
  if IsBound(A.agAutos) and IsGroup(A.agAutos) and Size(A.agAutos) = A.size then
    Y := A.agAutos;
  else
    Y := Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), p)));
  fi;
  b := RankAt(Y, p, a + 2);
  Print("GROUP ", [n, i], " ", StructureDescription(P),
        " a=", a, " sylRank=", b, " r=", LogP(Size(S), p),
        " |Aut|=", A.size, " EQUAL=", b = a, "\n");
  for M in NormalSubgroups(P) do
    if Size(M) <> p ^ a or not IsElementaryAbelian(M) then continue; fi;
    if not IsSubgroup(M, S) then continue; fi;
    hom := NaturalHomomorphismByNormalSubgroup(P, M);
    Q := Image(hom);
    if Size(Q) > 32 then
      Print("  skip large quotient ", Size(Q), "\n");
      continue;
    fi;
    pre := q -> PreImagesRepresentative(hom, q);
    for L0 in MaximalSubgroups(M) do
      if not IsSubgroup(L0, S) or not IsNormal(P, L0) then continue; fi;
      ext := false;
      for K in MaximalSubgroups(P) do
        if IsSubgroup(K, L0) and not IsSubgroup(K, M) then ext := true; fi;
      od;
      trivial := ForAll(GeneratorsOfGroup(P), g ->
                   ForAll(GeneratorsOfGroup(L0), x -> Comm(g, x) = One(P)));
      z1 := Z1dim(Q, Pcgs(L0), pre, p);
      b1 := B1dim(Q, Pcgs(L0), pre, p);
      h := z1 - b1;
      if trivial then
        if h <> LogP(Index(Q, FrattiniSubgroup(Q)), p) * LogP(Size(L0), p) then
          Print("  SOLVER-MISMATCH formula=",
                LogP(Index(Q, FrattiniSubgroup(Q)), p) * LogP(Size(L0), p),
                " solver=", h, "\n");
        fi;
      fi;
      if ext or h <> 1 then
        Print("  |L0|=", Size(L0), " extends=", ext, " trivial=", trivial,
              " h0=", h, "\n");
      fi;
      if ext and h <> 1 and b = a then
        Print("  REPAIR-FAIL\n");
      fi;
    od;
  od;
end;

Print("BEGIN EQH0B\n");
Check(8, 3);
Check(16, 3);
Check(256, 328);
Check(256, 330);
Print("END EQH0B\n");
QUIT;

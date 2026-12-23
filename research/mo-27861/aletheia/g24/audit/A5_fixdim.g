# A5: test Lp5b §5 fixed-point dimension on known a(Syl_p Aut)=a edges.
# Claim: if C>M, H=<w> order p, H ≠ T, lift x of w of order p, then
# the centralizer of c_x in D_M has dimension a/p + r, not a/p.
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

# D_M inside a pc copy of a Sylow, as the subgroup fixing M pointwise
# and inducing the identity on P/M. We compute it inside Aut as a pc group
# by solving on a pcgs.
BuildDM := function(P, M, p)
  local pc, n, Mgens, idxM, F, vars, rows, k, i, j, g, h, gh, row, sol, dim, basis, autos, imgs, Asub, iso, Y;
  pc := Pcgs(P);
  n := Length(pc);
  # An automorphism fixing M pointwise and id on P/M is determined by
  # pc[i] |-> z_i * pc[i] with z_i in M, z_i=1 if pc[i] in M, and the
  # map a homomorphism. Use GAP's AutomorphismGroup and filter: small orders.
  A := AutomorphismGroup(P);
  Y := SylowSubgroup(A, p);
  DM := Subgroup(Y, Filtered(GeneratorsOfGroup(Y), x -> true));
  # filter elements
  elts := Filtered(AsList(Y), a ->
            ForAll(GeneratorsOfGroup(M), m -> Image(a, m) = m) and
            ForAll(GeneratorsOfGroup(P), g -> Image(a, g) * g^-1 in M));
  return Group(elts);
end;

TestEdge := function(n, i, p)
  local P, A, Y, a, b, S, Z, Ms, M, C, W, hom, R, T, w, x, DM, cx, Fix, dfix, r, ap;
  P := SmallGroup(n, i);
  if IsAbelian(P) then return; fi;
  a := RankAt(P, p, 30);
  A := AutomorphismGroup(P);
  Y := Image(IsomorphismPcGroup(SylowSubgroup(A, p)));
  # rank of Sylow via the original, not the iso, to avoid remapping
  b := RankAt(Image(IsomorphismPcGroup(SylowSubgroup(AutomorphismGroup(P), p))), p, a + 1);
  if b <> a then
    Print("SKIP not equality ", [n, i], " a=", a, " b=", b, "\n");
    return;
  fi;
  Z := Centre(P); S := Omega(Z, p, 1);
  r := LogP(Size(S), p);
  # normal maxima
  Ms := Filtered(NormalSubgroups(P), N -> IsElementaryAbelian(N) and Size(N) = p^a);
  Print("EDGE ", [n, i], " a=", a, " r=", r, " d=", LogP(Index(P, FrattiniSubgroup(P)), p),
        " nNormMax=", Length(Ms), " |Aut|=", Size(A), "\n");
  for M in Ms do
    C := Centralizer(P, M);
    if Size(C) <= Size(M) then
      Print("  C=M\n");
      continue;
    fi;
    hom := NaturalHomomorphismByNormalSubgroup(P, M);
    W := Image(hom);
    R := Image(hom, C);
    # unique order-p subgroup of C/M?
    op := Filtered(AsList(R), x -> Order(x) = p);
    Print("  C>M |C/M|=", Size(R), " #order-p elts in C/M=", Length(op), "\n");
    # D_M
    DM := Filtered(AsList(SylowSubgroup(A, p)), alpha ->
            ForAll(AsList(M), m -> Image(alpha, m) = m) and
            ForAll(GeneratorsOfGroup(P), g -> Image(alpha, g) / g in M));
    Print("  |D_M|=", Length(DM), " expected p^a=", p^a, "\n");
    # order-p subgroups of W outside R
    outs := Filtered(AsList(W), w -> Order(w) = p and not w in R);
    if outs = [] then
      Print("  no H outside T\n");
      continue;
    fi;
    w := outs[1];
    # lift of order p
    x := PreImagesRepresentative(hom, w);
    # adjust by M to kill p-th power if possible
    # search m in M with (m*x)^p = 1
    x0 := fail;
    for m in AsList(M) do
      if Order(m * x) = p then x0 := m * x; break; fi;
    od;
    if x0 = fail then
      Print("  NO order-p lift of w  (freeness/lift claim fails) id=", [n, i], "\n");
      continue;
    fi;
    x := x0;
    cx := InnerAutomorphism(P, x);
    # fixed points of conjugation by cx on D_M
    Fix := Filtered(DM, d -> cx * d * cx^-1 = d);
    # also those with displacement of x in S
    DispS := Filtered(DM, d -> Image(d, x) / x in S);
    dfix := LogP(Length(Fix), p);
    ap := a / p;
    Print("  fixdim=", dfix, " a/p+r=", ap + r, " a/p=", ap,
          " |dispS|=", Length(DispS), " |Fix|=", Length(Fix),
          " equalS=", Length(Fix) = Length(DispS), "\n");
    if dfix <> ap + r then
      Print("  FIXED-DIM MISMATCH ", [n, i], " fixdim=", dfix,
            " claimed=", ap + r, " free-would-be=", ap, "\n");
    fi;
  od;
end;

Print("BEGIN FIXDIM\n");
for pair in [[27, 3], [27, 4], [81, 6], [81, 7], [125, 3], [125, 4],
             [243, 16], [243, 24]] do
  TestEdge(pair[1], pair[2], SmallestRootInt(pair[1]));
od;
Print("END FIXDIM\n");
QUIT;

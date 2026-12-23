# Lodd4 library: the certificate rho(g) = dim [K,_{p-1} g], K = Omega_1(Z(Phi(P))),
# the cohomological number h = dim H^1(P/Phi, K), and the explicit construction
# I_M * D inside Aut(P) used in the proof.
LODD4_DIR := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia";
Read(Concatenation(LODD4_DIR, "/screenlib.g"));
if not IsBound(LODD4_HBMAX) then LODD4_HBMAX := 729; fi;

# basis gs of P modulo Phi, basis b of K, action matrices T_i (row convention:
# row j of T_i = exponent vector of b[j]^gs[i]).
Lodd4Setup := function(P)
  local p, F, hom, V, bV, gs, K, b, k, q, T, S, r, d, Kfix, ok;
  p := PrimePGroup(P);
  F := FrattiniSubgroup(P);
  hom := NaturalHomomorphismByNormalSubgroup(P, F);
  V := Image(hom);
  bV := Pcgs(V);
  d := Length(bV);
  gs := List(bV, v -> PreImagesRepresentative(hom, v));
  K := Omega(Centre(F), p, 1);
  b := Pcgs(K);
  k := Length(b);
  q := GF(p);
  T := List(gs, x -> List(b, y -> ExponentsOfPcElement(b, y ^ x) * One(q)));
  S := Omega(Centre(P), p, 1);
  r := LogInt(Size(S), p);
  # fixed space of V on K must be S when S <= Phi
  if k > 0 then
    Kfix := NullspaceMat(TransposedMat(Concatenation(List(T, t -> TransposedMat(t - IdentityMat(k, q))))));
  else
    Kfix := [];
  fi;
  return rec(P := P, p := p, F := F, d := d, gs := gs, K := K, b := b, k := k, q := q,
             T := T, S := S, r := r, SinPhi := IsSubgroup(F, S), dimKfix := Length(Kfix));
end;

# action matrix of the coset with coordinate vector c (integers mod p)
Lodd4Mat := function(R, c)
  local X, i;
  X := IdentityMat(R.k, R.q);
  for i in [1 .. R.d] do X := X * R.T[i] ^ IntFFE(c[i] * One(R.q)); od;
  return X;
end;

# rho(c) = rank of (T_c - 1)^(p-1) on K
Lodd4Rho := function(R, c)
  if R.k = 0 then return 0; fi;
  return RankMat((Lodd4Mat(R, c) - IdentityMat(R.k, R.q)) ^ (R.p - 1));
end;

# all nonzero coordinate vectors of V
Lodd4Vecs := function(R)
  return Filtered(Tuples([0 .. R.p - 1], R.d), c -> not ForAll(c, x -> x = 0));
end;

# cocycle space Z^1(V,K) as list of row-vector tuples (Lop2 conventions);
# returns [basis of solutions in F_p^{dk}, dim Z^1]
Lodd4Cocycles := function(R)
  local k, d, q, M, N, L, i, j, Rm, sol;
  k := R.k; d := R.d; q := R.q;
  M := List(R.T, t -> t - IdentityMat(k, q));
  N := List(M, x -> x ^ (R.p - 1));
  L := [];
  for i in [1 .. d] do
    Rm := NullMat(k, k * d, q); Rm{[1 .. k]}{[(i - 1) * k + 1 .. i * k]} := TransposedMat(N[i]);
    Append(L, Rm);
    for j in [i + 1 .. d] do
      Rm := NullMat(k, k * d, q);
      Rm{[1 .. k]}{[(i - 1) * k + 1 .. i * k]} := TransposedMat(M[j]);
      Rm{[1 .. k]}{[(j - 1) * k + 1 .. j * k]} := -TransposedMat(M[i]);
      Append(L, Rm);
    od;
  od;
  sol := NullspaceMat(TransposedMat(L));
  return sol;
end;

# h = dim Z^1 - dim B^1, dim B^1 = k - dim K^V
Lodd4H := function(R)
  local z;
  z := Length(Lodd4Cocycles(R));
  return z - (R.k - R.dimKfix);
end;

# For a nonzero linear form lam on V (coordinates), K_H = fixed points of ker(lam),
# x any vector with lam(x)=1; returns r - rank(N_x | K_H), the lower bound for h.
Lodd4HyperBound := function(R, lam)
  local q, k, vecs, Hb, x, FixH, sub, Nx, img;
  q := R.q; k := R.k;
  vecs := Lodd4Vecs(R);
  Hb := Filtered(vecs, c -> IsZero(c * lam * One(q)));
  x := First(vecs, c -> (c * lam) mod R.p = 1);
  if Length(Hb) = 0 then
    FixH := IdentityMat(k, q);
  else
    FixH := NullspaceMat(TransposedMat(Concatenation(List(Hb, c -> TransposedMat(Lodd4Mat(R, c) - IdentityMat(k, q))))));
  fi;
  if Length(FixH) = 0 then return R.dimKfix; fi;
  Nx := (Lodd4Mat(R, x) - IdentityMat(k, q)) ^ (R.p - 1);
  img := FixH * Nx;
  return R.dimKfix - RankMat(img);
end;

# Summary record: d, k, r, h, rho list, rhomin, faithfulness of V on K,
# best hyperplane bound, and check of the inequalities h >= r - rho(g) for all g.
Lodd4Data := function(P)
  local R, vecs, rhos, h, lams, hb, faithful;
  R := Lodd4Setup(P);
  vecs := Lodd4Vecs(R);
  rhos := List(vecs, c -> Lodd4Rho(R, c));
  h := Lodd4H(R);
  if R.p ^ R.d <= LODD4_HBMAX and R.SinPhi then
    hb := Maximum(List(vecs, l -> Lodd4HyperBound(R, l)));
  else
    hb := R.r - Minimum(rhos);
  fi;
  faithful := ForAll(vecs, c -> Lodd4Mat(R, c) <> IdentityMat(R.k, R.q));
  return rec(R := R, d := R.d, k := R.k, r := R.r, rfix := R.dimKfix, SinPhi := R.SinPhi,
             h := h, rhomin := Minimum(rhos), rhomax := Maximum(rhos), hb := hb,
             faithful := faithful,
             ok := (not R.SinPhi) or (R.dimKfix = R.r and h >= hb and hb >= R.r - Minimum(rhos)));
end;

# all conjugacy-class representatives of elementary abelian subgroups of maximal order
Lodd4MaxElAb := function(G)
  local L, reps, m;
  L := LatticeByCyclicExtension(G, IsElementaryAbelian);
  reps := List(ConjugacyClassesSubgroups(L), Representative);
  m := Maximum(List(reps, Size));
  return Filtered(reps, H -> Size(H) = m);
end;

# Explicit construction (proof, case t=0): for a maximum M <= Phi build the cocycle
# automorphisms D = {x -> x f(xPhi)} and the inner automorphisms by M, check that
# <D, I_M> is elementary abelian of dimension a - r + h, fixes Phi pointwise on D.
Lodd4Construct := function(P)
  local D0, R, p, Ms, a, ts, M, sol, auts, v, imgs, f, i, el, inn, B, dimB, h;
  D0 := Lodd4Data(P);
  R := D0.R; p := R.p;
  Ms := Lodd4MaxElAb(P);
  a := LogInt(Size(Ms[1]), p);
  ts := List(Ms, M -> LogInt(Index(ClosureGroup(M, R.F), R.F), p));
  M := First(Ms, M -> IsSubgroup(R.F, M));
  if M = fail then
    return rec(a := a, t := Maximum(ts), constructed := false, data := D0);
  fi;
  if not IsSubgroup(M, R.K) then Error("K not in M"); fi;
  sol := Lodd4Cocycles(R);
  auts := [];
  for v in sol do
    imgs := [];
    for i in [1 .. R.d] do
      el := PcElementByExponents(R.b, List(v{[(i - 1) * R.k + 1 .. i * R.k]}, IntFFE));
      Add(imgs, R.gs[i] * el);
    od;
    f := GroupHomomorphismByImages(P, P, R.gs, imgs);
    if f = fail or not IsBijective(f) then Error("cocycle not automorphism"); fi;
    if not ForAll(GeneratorsOfGroup(R.F), y -> Image(f, y) = y) then Error("Phi not fixed"); fi;
    Add(auts, f);
  od;
  inn := List(MinimalGeneratingSet(M), m -> ConjugatorAutomorphism(P, m));
  B := Group(Concatenation(auts, inn, [IdentityMapping(P)]));
  if not IsElementaryAbelian(B) then Error("I_M D not elementary abelian"); fi;
  dimB := LogInt(Size(B), p);
  h := D0.h;
  return rec(a := a, t := Maximum(ts), constructed := true, dimB := dimB,
             expected := a - R.r + h, data := D0,
             ok := dimB = a - R.r + h and dimB >= a - D0.rhomin);
end;

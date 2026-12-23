# U2 library: explicit relative successor T_Q(P) of a cover pi : P ->> Q,
# lifting groups Lambda, central automorphisms, directness and central-lift tests.
LoadPackage("autpgrp");

# cover from a normal subgroup N of P with P/N iso Q
U2Cover := function(P, N, Q)
  local hom, F, iso;
  hom := NaturalHomomorphismByNormalSubgroup(P, N);
  F := Image(hom);
  iso := IsomorphismGroups(F, Q);
  if iso = fail then return fail; fi;
  return CompositionMapping(iso, hom);
end;

# induced automorphism of Q from a in Aut(P) stabilising ker pi
U2Induced := function(P, pi, Q, a)
  local gens;
  gens := GeneratorsOfGroup(Q);
  return GroupHomomorphismByImages(Q, Q, gens,
     List(gens, g -> Image(pi, Image(a, PreImagesRepresentative(pi, g)))));
end;

# data of a cover: AN = Stab_{Aut P}(N), rho : AN -> AutQ, Lambda, R
U2Data := function(P, pi, Q, AutQ)
  local AP, N, AN, gens, rho, Lam;
  AP := AutomorphismGroup(P);
  N := Kernel(pi);
  AN := Stabilizer(AP, N, function(U, a) return Image(a, U); end);
  gens := GeneratorsOfGroup(AN);
  if Length(gens) = 0 then gens := [IdentityMapping(P)]; fi;
  rho := GroupHomomorphismByImages(AN, AutQ, gens,
           List(gens, a -> U2Induced(P, pi, Q, a)));
  Lam := Image(rho);
  return rec(AN := AN, rho := rho, Lambda := Lam, R := Kernel(rho), N := N);
end;

U2Inn := function(Q, AutQ)
  return Subgroup(AutQ, List(GeneratorsOfGroup(Q), g -> InnerAutomorphism(Q, g)));
end;

U2Autc := function(Q, AutQ)
  local Z;
  Z := Centre(Q);
  return Subgroup(AutQ, Filtered(AsList(AutQ),
     a -> ForAll(GeneratorsOfGroup(Q), g -> g^-1 * Image(a, g) in Z)));
end;

# T_Q(P) = {(q,b) in Q x Aut P : pi b = c_q pi} as a subgroup of Q x (perm image of A0),
# GAP multiplies automorphisms as right actions (a*b = first a, then b), and
# InnerAutomorphism(Q,q) is y -> q^-1 y q, a homomorphism in that convention; the set
# {(q,a) : lambda_a = InnerAutomorphism(Q,q)} is then isomorphic over Q to the
# mathematical T_Q(P) via (q,a) -> (q,a^-1).
U2TQ := function(P, pi, Q, AutQ, dat)
  local Inn, A0, isoA, Ap, D, e1, e2, gens, a, img, q, T, prT, Zq;
  Inn := U2Inn(Q, AutQ);
  A0 := PreImage(dat.rho, Inn);
  isoA := IsomorphismPermGroup(A0);
  Ap := Image(isoA);
  D := DirectProduct(Q, Ap);
  e1 := Embedding(D, 1); e2 := Embedding(D, 2);
  gens := [];
  for a in GeneratorsOfGroup(A0) do
    img := Image(dat.rho, a);
    q := First(AsList(Q), x -> InnerAutomorphism(Q, x) = img);
    if q = fail then Error("no q"); fi;
    Add(gens, Image(e1, q) * Image(e2, Image(isoA, a)));
  od;
  Zq := Centre(Q);
  Append(gens, List(GeneratorsOfGroup(Zq), z -> Image(e1, z)));
  if Length(gens) = 0 then gens := [One(D)]; fi;
  T := Subgroup(D, gens);
  prT := RestrictedMapping(Projection(D, 1), T);
  return rec(T := T, pi := prT, ZQ1 := Image(e1, Zq), A0 := A0);
end;

# direct over Q: P iso Q x N over Q  <=>  C_P(N) N = P and Z(N) has a complement in C_P(N)
U2IsDirect := function(P, N)
  local C;
  C := Centralizer(P, N);
  if Size(C) * Size(N) / Size(Intersection(C, N)) <> Size(P) then return false; fi;
  return Length(ComplementClassesRepresentatives(C, Intersection(C, N))) > 0;
end;

# does Z(Q) lift to a central subgroup of P mapped isomorphically onto Z(Q)?
U2CentralLift := function(P, pi, Q)
  local ZQ, Y, N, c;
  ZQ := Centre(Q);
  Y := Intersection(Centre(P), PreImage(pi, ZQ));
  if Size(Image(pi, Y)) <> Size(ZQ) then return false; fi;
  N := Intersection(Y, Kernel(pi));
  for c in ComplementClassesRepresentatives(Y, N) do
    if Size(Image(pi, c)) = Size(ZQ) then return true; fi;
  od;
  return false;
end;

# all covers (one iso per normal subgroup) of Q by groups of order n
U2Covers := function(Q, n)
  local res, i, P, N;
  res := [];
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, i);
    for N in NormalSubgroups(P) do
      if Size(N) = n / Size(Q) and IdGroup(P/N) = IdGroup(Q) then
        Add(res, [i, P, N, U2Cover(P, N, Q)]);
      fi;
    od;
  od;
  return res;
end;

# local test of Lemma A on one cover; returns record of booleans
U2LocalTest := function(Q, AutQ, Inn, Autc, P, N, pi, maxT)
  local dat, tq, T, piT, datT, r;
  dat := U2Data(P, pi, Q, AutQ);
  tq := U2TQ(P, pi, Q, AutQ, dat);
  T := tq.T; piT := tq.pi;
  r := rec();
  r.order := Size(T) = Size(Q) * Size(dat.R);
  r.A1 := IsSubgroup(Centre(T), tq.ZQ1) and Size(Image(piT, tq.ZQ1)) = Size(Centre(Q))
          and Size(Intersection(tq.ZQ1, Kernel(piT))) = 1;
  r.A1lift := U2CentralLift(T, piT, Q);
  r.liftP := U2CentralLift(P, pi, Q);
  r.autcP := IsSubgroup(dat.Lambda, Autc);
  r.directP := U2IsDirect(P, N);
  r.directT := U2IsDirect(T, Kernel(piT));
  r.centralN := IsSubgroup(Centre(P), N);
  r.sizeT := Size(T);
  if Size(T) <= maxT then
    datT := U2Data(T, piT, Q, AutQ);
    r.A2 := IsSubgroup(datT.Lambda, Autc) and IsSubgroup(datT.Lambda, Inn);
    r.mono := IsSubgroup(datT.Lambda, dat.Lambda);
  else
    r.A2 := "skip"; r.mono := "skip";
  fi;
  return r;
end;

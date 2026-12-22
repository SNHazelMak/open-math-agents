# Family F3: twisted triple fibre product.
# Given P0, N0 <= P0 with V = P0/N0 = C2^2 and s in GL(V) of order 3, let
#   P = { (p1,p2,p3) in P0^3 : pi(p2) = s(pi(p1)), pi(p3) = s^2(pi(p1)) }.
# The cyclic shift (p1,p2,p3) -> (p2,p3,p1) is an automorphism of P fixing N = N0^3 and acting as s on
# P/N = V, so it permutes the three maximal subgroups over N: G1 ~= G2 ~= G3 automatically.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

F3Kernels := function(P)
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4);
  c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
  res := []; seen := [];
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
      Add(res, PreImage(hab, Kernel(hom)));
    fi;
  od;
  return res;
end;;

F3Quick := G -> [AbelianInvariants(G), Size(Centre(G)), Exponent(G), Size(DerivedSubgroup(G)),
                 Number(G, x -> x^2 = One(G))];;

# returns [P, N] (P as a pc group)
F3Build := function(P0, N0)
  local pi, V, bv, sv, D3, e, lift, gens, P, N, n, v, iso;
  pi := NaturalHomomorphismByNormalSubgroup(P0, N0);
  V := Image(pi);
  bv := Pcgs(V);
  # s: bv[1] -> bv[2] -> bv[1]*bv[2] -> bv[1]
  sv := function(x)
    local ex;
    ex := ExponentsOfPcElement(bv, x);
    return bv[2]^ex[1] * (bv[1]*bv[2])^ex[2];
  end;
  D3 := DirectProduct(P0, P0, P0);
  e := List([1..3], i -> Embedding(D3, i));
  lift := x -> PreImagesRepresentative(pi, x);
  gens := [];
  for n in GeneratorsOfGroup(N0) do
    Append(gens, List(e, f -> Image(f, n)));
  od;
  for v in bv do
    Add(gens, Image(e[1], lift(v)) * Image(e[2], lift(sv(v))) * Image(e[3], lift(sv(sv(v)))));
  od;
  P := Subgroup(D3, gens);
  N := Subgroup(D3, Concatenation(List(GeneratorsOfGroup(N0), n -> List(e, f -> Image(f, n)))));
  iso := IsomorphismPcGroup(P);
  return [Image(iso), Image(iso, N)];
end;;

F3Test := function(P, N)
  local Ms, qN, M, nq, ni, ns, q, c2;
  Ms := F3Kernels(P);
  qN := F3Quick(N); nq := 0; ni := 0; ns := 0; c2 := 0;
  for M in Ms do
    if Index(P, Intersection(M, N)) = 16 then c2 := c2 + 1; fi;
    q := F3Quick(M);
    if q = qN then
      nq := nq + 1;
      if IsomorphismGroups(M, N) <> fail then ni := ni + 1; fi;
    fi;
  od;
  return [Length(Ms), c2, nq, ni];
end;;

F3Run := function(ord, ids)
  local id, P0, phi, Vq, Ns, N0, b, r, cnt, hits;
  hits := [];
  for id in ids do
    P0 := SmallGroup(ord, id);
    if Length(AbelianInvariants(P0)) >= 2 then
      Ns := Filtered(NormalSubgroups(P0), X -> Index(P0, X) = 4 and IsSubset(X, FrattiniSubgroup(P0))
                     and IsElementaryAbelian(P0 / X));
      for N0 in Ns do
        b := F3Build(P0, N0);
        if ForAny(AbelianInvariants(b[1]), x -> x mod 4 = 0) and not IsAbelian(b[1]) then
          r := F3Test(b[1], b[2]);
          if r[3] > 0 then
            Print("P0=", [ord, id], " N0=", IdGroup(N0), " |P|=", Size(b[1]), " res=", r, "\n");
          fi;
          if r[4] > 0 then Print("HIT\n"); Add(hits, [ord, id, N0]); fi;
        fi;
      od;
    fi;
  od;
  Print("done ", ord, " ", ids[1], "..", ids[Length(ids)], " hits=", Length(hits), "\n");
  return hits;
end;;

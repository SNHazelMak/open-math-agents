# Family F2: P = 2-quotient of < t,a,b | sigma-closed relators >, sigma: t->t, a->b, b->(ab)^-1,
# with t acting on X = <a,b> by a^t = w, b^t = sigma(w), (ab)^-1^t = sigma^2(w), plus w*sigma(w)*sigma^2(w) = 1.
# sigma descends to every class-c 2-quotient, fixes N = <t>Phi(P) and permutes the three G's.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;
F2F := FreeGroup("t", "a", "b");;
F2g := GeneratorsOfGroup(F2F);;
F2sig := GroupHomomorphismByImages(F2F, F2F, F2g, [F2g[1], F2g[3], (F2g[2]*F2g[3])^-1]);;
F2Orb := w -> [w, Image(F2sig, w), Image(F2sig, Image(F2sig, w))];;

F2Kernels := function(P)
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

F2Quick := G -> [AbelianInvariants(G), Size(Centre(G)), Exponent(G), Size(DerivedSubgroup(G)),
                 Number(G, x -> x^2 = One(G))];;

# returns [#kernels, #same-size, #quick-match, #iso, best-mismatch-example]
F2Test := function(P, t)
  local N, Ms, qN, M, nq, ni, ns, q, ex, case2;
  N := ClosureGroup(FrattiniSubgroup(P), t);
  if Index(P, N) <> 4 then return fail; fi;
  Ms := F2Kernels(P);
  qN := F2Quick(N); nq := 0; ni := 0; ns := 0; ex := []; case2 := 0;
  for M in Ms do
    if Index(P, Intersection(M, N)) = 16 then case2 := case2 + 1; fi;
    ns := ns + 1;
    q := F2Quick(M);
    if q = qN then
      nq := nq + 1;
      if IsomorphismGroups(M, N) <> fail then ni := ni + 1; fi;
    elif ex = [] then ex := [q, qN];
    fi;
  od;
  return [Length(Ms), case2, nq, ni, ex];
end;;

F2Make := function(w, k, m, cls)
  local t, a, b, R, Q, epi, P, ims;
  t := F2g[1]; a := F2g[2]; b := F2g[3];
  R := [t^(2^m)];
  Append(R, F2Orb(a^(2^k)));
  Append(R, F2Orb(t^-1*a*t*w^-1));
  Append(R, F2Orb(w * Image(F2sig, w) * Image(F2sig, Image(F2sig, w))));
  Q := F2F / R;
  epi := EpimorphismPGroup(Q, 2, cls);
  P := Image(epi);
  ims := List(GeneratorsOfGroup(Q), x -> Image(epi, x));
  return [P, ims];
end;;

F2Run := function(seed, trials, maxsize)
  local k, i, w, a, b, r, P, ims, len, x, cls, m, kk, res, hits;
  Reset(GlobalMersenneTwister, seed);
  a := F2g[2]; b := F2g[3]; hits := [];
  for i in [1..trials] do
    len := Random([1..4]);
    w := a;
    for k in [1..len] do
      x := Random([a, b, a*b]);
      w := w * Random([x^2, x^-2, Comm(a, b), Comm(a, b)^-1, Comm(x, a), Comm(x, b), x^4]);
    od;
    cls := Random([3..6]); m := Random([2..4]); kk := Random([2..4]);
    r := F2Make(w, kk, m, cls);
    P := r[1];
    if Size(P) >= 512 and Size(P) <= maxsize and not IsAbelian(P) then
      res := F2Test(P, r[2][1]);
      Print("i=", i, " w=", w, " k=", kk, " m=", m, " c=", cls, " |P|=", Size(P),
            " d=", Length(AbelianInvariants(P)), " res=", res, "\n");
      if res <> fail and res[4] > 0 then Print("HIT\n"); Add(hits, [w, kk, m, cls]); fi;
    fi;
  od;
  return hits;
end;;

# Family F1: P = X x|_u C_{2^m}, X = Z[w]/2^k (Eisenstein integers mod 2^k, w^2+w+1=0),
# sigma = multiplication by w on X (fixing t), t acting by multiplication by a unit u = 1 mod 2.
# sigma commutes with u, so sigma extends to Aut(P), fixes N = <t>Phi(P) and permutes the three G's.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;

F1Kernels := function(P)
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

F1Quick := G -> [AbelianInvariants(G), Size(Centre(G)), Exponent(G), Size(DerivedSubgroup(G)),
                 Number(G, x -> x^2 = One(G))];;

# matrix of multiplication by alpha+beta*w on basis (1,w), acting on column vectors
F1Mat := function(al, be)
  return [[al, -be], [be, al - be]];
end;;

F1Build := function(k, m, al, be)
  local X, gx, U, auto, C, hom, P, Aut, imgs, v;
  X := AbelianGroup(IsPcGroup, [2^k, 2^k]);
  gx := IndependentGeneratorsOfAbelianGroup(X);
  U := F1Mat(al, be) mod 2^k;
  imgs := List([1, 2], j -> gx[1]^U[1][j] * gx[2]^U[2][j]);
  auto := GroupHomomorphismByImages(X, X, gx, imgs);
  if auto = fail or not IsBijective(auto) then return fail; fi;
  C := CyclicGroup(IsPcGroup, 2^m);
  if Order(auto) > 2^m then return fail; fi;
  hom := GroupHomomorphismByImages(C, AutomorphismGroup(X), [MinimalGeneratingSet(C)[1]], [auto]);
  if hom = fail then return fail; fi;
  P := SemidirectProduct(C, hom, X);
  return [P, Image(Embedding(P, 1), MinimalGeneratingSet(C)[1]), Image(Embedding(P, 2))];
end;;

F1Test := function(P, t)
  local N, Ms, qN, M, out, q;
  N := ClosureGroup(FrattiniSubgroup(P), t);
  if Index(P, N) <> 4 then return fail; fi;
  Ms := F1Kernels(P);
  qN := F1Quick(N); out := [];
  for M in Ms do
    if Size(M) = Size(N) and M <> N then
      q := F1Quick(M);
      if q = qN then
        if IsomorphismGroups(M, N) <> fail then
          Add(out, Index(P, Intersection(M, N)));
        else
          Add(out, -Index(P, Intersection(M, N)));
        fi;
      else
        Add(out, [q, qN]);
      fi;
    fi;
  od;
  return out;
end;;

F1Run := function(krange, mrange, maxsize)
  local k, m, al, be, b, seen, P, r;
  for k in krange do
    for m in mrange do
      if 4^k * 2^m >= 512 and 4^k * 2^m <= maxsize then
        seen := [];
        for al in [1, 3 .. 2^k - 1] do
          for be in [0, 2 .. 2^k - 2] do
            b := F1Build(k, m, al, be);
            if b <> fail and not IsAbelian(b[1]) then
              r := F1Test(b[1], b[2]);
              Print("k=", k, " m=", m, " u=", al, "+", be, "w |P|=", Size(b[1]), " res=", r, "\n");
            fi;
          od;
        od;
      fi;
    od;
  od;
end;;

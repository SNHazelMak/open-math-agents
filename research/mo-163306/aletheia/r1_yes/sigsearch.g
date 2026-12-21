# Random search in the sigma-symmetric d=3 family (Case 2 target).
# F = <t,a,b>, sigma: t->t, a->b, b->(ab)^-1 (order 3). Relator sets are sigma-closed, so every
# 2-quotient P inherits sigma, which fixes N = <t>Phi(P) and permutes the three maximal subgroups
# over N; hence G1 ~= G2 ~= G3 automatically. We only test whether some C4-kernel M is ~= N.
SizeScreen([4000, 24]);;
LoadPackage("smallgrp");;
R1F := FreeGroup("t", "a", "b");;
R1g := GeneratorsOfGroup(R1F);;
R1sig := GroupHomomorphismByImages(R1F, R1F, R1g, [R1g[1], R1g[3], (R1g[2]*R1g[3])^-1]);;
R1Orbit := w -> [w, Image(R1sig, w), Image(R1sig, Image(R1sig, w))];;
R1RandWord := function(len)
  local w, i;
  w := One(R1F);
  for i in [1..len] do w := w * Random(R1g)^Random([-1, 1]); od;
  return w;
end;;

R1Kernels := function(P)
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

R1Quick := G -> [AbelianInvariants(G), Size(Centre(G)), Exponent(G), Size(DerivedSubgroup(G)),
                 Number(G, x -> x^2 = One(G))];;

# returns list of [caseNo, M] with M ~= N
R1Test := function(P, epi, tim)
  local N, Ms, qN, M, out, q;
  N := ClosureGroup(FrattiniSubgroup(P), Image(epi, R1g[1]));
  if Index(P, N) <> 4 then return fail; fi;
  Ms := R1Kernels(P);
  qN := fail; out := [];
  for M in Ms do
    if Size(M) = Size(N) and M <> N then
      if qN = fail then qN := R1Quick(N); fi;
      q := R1Quick(M);
      if q = qN then
        if IsomorphismGroups(M, N) <> fail then
          Add(out, [Index(P, Intersection(M, N)), M]);
        else
          Add(out, [-Index(P, Intersection(M, N)), M]);
        fi;
      fi;
    fi;
  od;
  return [N, Length(Ms), out];
end;;

R1Run := function(seed, trials, maxsize)
  local rs, k, R, w, ex, Q, epi, P, r, cls, nr, len, i, found;
  Reset(GlobalMersenneTwister, seed);
  found := [];
  for k in [1..trials] do
    ex := Random([[8, 4], [8, 8], [16, 4], [4, 8], [16, 8], [4, 4]]);
    R := [R1g[1]^ex[1]];
    Append(R, R1Orbit(R1g[2]^ex[2]));
    nr := Random([1..3]);
    for i in [1..nr] do
      len := Random([4..10]);
      Append(R, R1Orbit(R1RandWord(len)));
    od;
    Q := R1F / R;
    cls := Random([3..6]);
    epi := EpimorphismPGroup(Q, 2, cls);
    P := Image(epi);
    if Size(P) >= 512 and Size(P) <= maxsize then
      # map free generators to P
      epi := GroupHomomorphismByImagesNC(R1F, P, R1g, List(GeneratorsOfGroup(Q), x -> Image(epi, x)));
      r := R1Test(P, epi, 0);
      if r <> fail then
        Print("T ", k, " |P|=", Size(P), " cls=", cls, " ex=", ex, " #M=", r[2], " res=",
              List(r[3], x -> x[1]), " R=", R, "\n");
        if ForAny(r[3], x -> x[1] > 0) then
          Print("HIT ", R, " class ", cls, "\n");
          Add(found, [R, cls]);
        fi;
      fi;
    fi;
  od;
  return found;
end;;

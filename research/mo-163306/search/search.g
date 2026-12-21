# Exhaustive search for mo-163306 witnesses among SmallGroup(2^n, i).
# A witness is (P, M, N): P/M = C4, P/N = C2^2, M ~= N, and the three maximal
# subgroups of P containing N pairwise isomorphic.
#
# N contains Phi(P), so N runs over codimension-2 subspaces of V = P/Phi(P).
# The maximal subgroups are kernels of nonzero functionals f on V; the three
# overgroups of N = ker f1 /\ ker f2 are ker f1, ker f2 and ker (f1+f2).
#
# Output lines (appended to `outfile`):
#   TRIPLE n i idN idG hasM   three overgroups of N pairwise isomorphic;
#                             hasM = some M with P/M = C4 has M ~= N
#   HIT n i idN idG           full witness
#   DONE n from to count      end of a range

LoadPackage("smallgrp");

MOKernelsToC4 := function(P)
  # all normal M with P/M cyclic of order 4
  local hab, A, gens, ords, res, tuples, t, C4, c, hom, seen;
  hab := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hab);
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C4 := CyclicGroup(IsPcGroup, 4);
  c := MinimalGeneratingSet(C4)[1];
  tuples := Cartesian(List(ords, function(o)
    if o mod 4 = 0 then return [0..3]; else return [0, 2]; fi; end));
  res := [];
  seen := [];
  for t in tuples do
    if ForAny(t, x -> x mod 2 = 1) and not (t in seen) then
      Add(seen, List(t, x -> (4 - x) mod 4));
      hom := GroupHomomorphismByImagesNC(A, C4, gens, List(t, x -> c^x));
      Add(res, PreImage(hab, Kernel(hom)));
    fi;
  od;
  return res;
end;

MOCheckGroup := function(n, i, outfile)
  local P, ab, d, phi, V, pc, funcs, maxinv, maxsub, f, kerbasis, K, H,
        idcache, getid, f1, f2, i1, i2, i3, N, idN, Ms, idsM, idsG, nTriples, inv;
  P := SmallGroup(2^n, i);
  ab := AbelianInvariants(P);
  d := Length(ab);
  if d < 2 or not ForAny(ab, x -> x mod 4 = 0) then return 0; fi;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  pc := Pcgs(V);
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  maxsub := [];
  maxinv := [];
  for f in funcs do
    kerbasis := NullspaceMat(TransposedMat([f]));
    K := Subgroup(V, List(kerbasis, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
    H := PreImage(phi, K);
    Add(maxsub, H);
    Add(maxinv, AbelianInvariants(H));
  od;
  idcache := [];
  getid := function(t)
    if not IsBound(idcache[t]) then idcache[t] := IdGroup(maxsub[t]); fi;
    return idcache[t];
  end;
  Ms := fail;
  nTriples := 0;
  for i1 in [1..Length(funcs)] do
    for i2 in [i1 + 1..Length(funcs)] do
      f1 := funcs[i1]; f2 := funcs[i2];
      i3 := Position(funcs, f1 + f2);
      if i3 > i2 then
        inv := [maxinv[i1], maxinv[i2], maxinv[i3]];
        if inv[1] = inv[2] and inv[2] = inv[3] then
          idsG := [getid(i1), getid(i2), getid(i3)];
          if idsG[1] = idsG[2] and idsG[2] = idsG[3] then
            nTriples := nTriples + 1;
            N := Intersection(maxsub[i1], maxsub[i2]);
            idN := IdGroup(N);
            if Ms = fail then
              Ms := MOKernelsToC4(P);
              idsM := List(Ms, IdGroup);
            fi;
            AppendTo(outfile, "TRIPLE ", n, " ", i, " ", idN, " ", idsG[1], " ", idN in idsM, "\n");
            if idN in idsM then
              AppendTo(outfile, "HIT ", n, " ", i, " ", idN, " ", idsG[1], "\n");
            fi;
          fi;
        fi;
      fi;
    od;
  od;
  return nTriples;
end;

# Near-miss statistics: for every N (codim-2 over Phi) isomorphic to some M,
# report the number of isomorphic pairs among the three overgroups (0, 1 or 3).
# Line: PAIR n i idN score idsG   (requires |P| <= 512 so that IdGroup works on N, M)
MOIso := function(A, B)
  if Size(A) <> Size(B) then return false; fi;
  if AbelianInvariants(A) <> AbelianInvariants(B) then return false; fi;
  if Size(A) <= 256 then return IdGroup(A) = IdGroup(B); fi;
  return IsomorphismGroups(A, B) <> fail;
end;

MOPairGroup := function(P, tag, outfile)
  local ab, d, phi, V, pc, funcs, maxsub, f, kerbasis, K, Ms, invM, idsM,
        i1, i2, i3, N, G, score, best, invN;
  ab := AbelianInvariants(P);
  d := Length(ab);
  if d < 2 or not ForAny(ab, x -> x mod 4 = 0) then return -1; fi;
  Ms := MOKernelsToC4(P);
  invM := Set(Ms, AbelianInvariants);
  idsM := fail;
  phi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(phi);
  pc := Pcgs(V);
  funcs := Filtered(Tuples([0, 1] * Z(2), d), v -> not IsZero(v));
  maxsub := [];
  for f in funcs do
    kerbasis := NullspaceMat(TransposedMat([f]));
    K := Subgroup(V, List(kerbasis, v -> Product([1..d], t -> pc[t]^IntFFE(v[t]))));
    Add(maxsub, PreImage(phi, K));
  od;
  best := -1;
  for i1 in [1..Length(funcs)] do
    for i2 in [i1 + 1..Length(funcs)] do
      i3 := Position(funcs, funcs[i1] + funcs[i2]);
      if i3 > i2 then
        N := Intersection(maxsub[i1], maxsub[i2]);
        invN := AbelianInvariants(N);
        if invN in invM and ForAny(Ms, M -> MOIso(M, N)) then
          G := [maxsub[i1], maxsub[i2], maxsub[i3]];
          score := Number([[1,2],[1,3],[2,3]], p -> MOIso(G[p[1]], G[p[2]]));
          AppendTo(outfile, "PAIR ", tag, " ", score, "\n");
          if score > best then best := score; fi;
          if score = 3 then AppendTo(outfile, "HIT ", tag, "\n"); fi;
        fi;
      fi;
    od;
  od;
  return best;
end;

MOPairRange := function(n, from, to, outfile)
  local i, b, hist;
  hist := [0, 0, 0, 0, 0];
  for i in [from..to] do
    b := MOPairGroup(SmallGroup(2^n, i), Concatenation(String(n), " ", String(i)), outfile);
    hist[b + 2] := hist[b + 2] + 1;
  od;
  AppendTo(outfile, "PDONE ", n, " ", from, " ", to, " hist(-1,0,1,2,3)=", hist, "\n");
end;

MORange := function(n, from, to, outfile)
  local i, cnt;
  cnt := 0;
  for i in [from..to] do
    cnt := cnt + MOCheckGroup(n, i, outfile);
  od;
  AppendTo(outfile, "DONE ", n, " ", from, " ", to, " ", cnt, "\n");
end;

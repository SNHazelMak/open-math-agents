# H6 library: involution-annihilator hyperplane tests
H6T := function(X)
  local reps;
  reps := Filtered(List(ConjugacyClasses(X), Representative), x -> Order(x) = 2);
  if Length(reps) = 0 then return TrivialSubgroup(X); fi;
  return NormalClosure(X, Subgroup(X, reps));
end;;
H6U := X -> ClosureGroup(H6T(X), FrattiniSubgroup(X));;
H6a := X -> Log(Index(X, H6U(X)), 2);;
H6Iso := function(A, B)
  if Size(A) <> Size(B) then return false; fi;
  if Size(A) <= 256 and Size(A) <> 512 then return IdGroup(A) = IdGroup(B); fi;
  if AbelianInvariants(A) <> AbelianInvariants(B) then return false; fi;
  if Size(Centre(A)) <> Size(Centre(B)) then return false; fi;
  return IsomorphismGroups(A, B) <> fail;
end;;
H6Inv := X -> Number(ConjugacyClasses(X), c -> Order(Representative(c)) = 2);;
# number of involutions of X lying outside Y (Y <= X)
H6ExtInv := function(X, Y)
  return Sum(Filtered(ConjugacyClasses(X), c -> Order(Representative(c)) = 2 and not Representative(c) in Y), Size);
end;;
# Analyse one Case-2 marking (P,M,N) with Gs = the three overgroups of N.
H6Marking := function(P, M, N, Gs)
  local D, K, L, E, t, H, r, J, S, fixed, x, v, EvU, aG, ext, Tp, desc, okFixed, Jlist;
  r := rec();
  D := Intersection(M, N);
  K := ClosureGroup(M, FrattiniSubgroup(P));
  L := Intersection(N, K);
  E := List(Gs, G -> Intersection(G, K));
  t := First(GeneratorsOfGroup(N), x -> not x in K);
  if t = fail then t := First(AsList(N), x -> not x in K); fi;
  r.aN := H6a(N); r.aM := H6a(M); r.aG := List(Gs, H6a); r.aP := H6a(P);
  r.ext := List(Gs, G -> H6ExtInv(G, N));
  Tp := H6T(P);
  r.TPinM := IsSubset(M, Tp);
  r.TPinK := IsSubset(K, Tp);
  r.invKminusM := H6ExtInv(K, M) > 0;
  # involution counts per D-coset of K: identity i(t^2 D) = sum_v i(m_v D) from c(M) = c(N)
  r.iT2D := H6ExtInv(L, D);
  r.iMvD := List(Gs, G -> H6ExtInv(Intersection(G, M), D));
  r.identityOK := r.iT2D = Sum(r.iMvD);
  r.TPDeqK := ClosureGroup(Tp, D) = K;
  r.Gpairs := Filtered(Combinations([1..3], 2), p -> H6Iso(Gs[p[1]], Gs[p[2]]));
  r.Epairs := Filtered(Combinations([1..3], 2), p -> H6Iso(E[p[1]], E[p[2]]));
  r.guard := r.aN = 1 and ForAll(r.ext, e -> e > 0);
  r.loc := r.aN = 1;
  if r.loc then
    r.EvCanon := ForAll(Filtered([1..3], v -> r.ext[v] > 0), v -> H6U(Gs[v]) = E[v]);
    r.nCanon := Number([1..3], v -> H6U(Gs[v]) = E[v]);
    H := H6U(M);
    r.Hindex2 := Index(M, H) = 2;
    r.HisoL := H6Iso(H, L);
    r.t4inH := t^4 in H;
    r.KH := AbelianInvariants(K / H);
    r.KL := AbelianInvariants(K / L);
    # consistency of L5: cyclic iff t^4 notin H
    r.L5ok := (r.KH = [4]) = (not r.t4inH);
    # transfer: Gv ~ Gw  ==> Ev ~ Ew
    r.transferOK := IsSubset(r.Epairs, Filtered(r.Gpairs, p -> r.ext[p[1]] > 0 and r.ext[p[2]] > 0));
  fi;
  # Theorem 2 family (computed whenever a(N) = 1)
  if r.loc then
    S := Filtered(MaximalSubgroups(M), J -> not t^4 in J and H6Iso(J, L));
    r.S := Length(S);
    fixed := Filtered(S, J -> J^(t^2) = J);
    r.Sfixed := Length(fixed);
    r.fixedOK := ForAll(fixed, J -> IsNormal(K, J) and AbelianInvariants(K / J) = [4]);
  fi;
  return r;
end;;
H6Scan := function(n, ids, tlimit)
  local start, i, P, Ms, tt, maxsub, tr, N, Gs, ms, M, r, out, stats;
  start := Runtime(); stats := rec(groups := 0, markings := 0, guard := 0, descentBit := 0, fail := 0);
  out := [];
  for i in ids do
    if Runtime() - start > tlimit then Print("TIMECAP at id ", i, "\n"); break; fi;
    P := SmallGroup(n, i);
    if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), x -> x mod 4 = 0) then continue; fi;
    stats.groups := stats.groups + 1;
    Ms := EvKernelsToC4(P); tt := EvTriples(P); maxsub := tt[1];
    for tr in tt[2] do
      N := tr[1]; Gs := maxsub{tr[2]};
      ms := Filtered(Ms, M -> ClosureGroup(M, N) = P and H6Iso(M, N));
      for M in ms do
        r := H6Marking(P, M, N, Gs);
        stats.markings := stats.markings + 1;
        if r.loc then
          stats.guard := stats.guard + 1;
          if not r.t4inH then stats.descentBit := stats.descentBit + 1; fi;
          if not (r.EvCanon and r.Hindex2 and r.HisoL and r.L5ok and r.transferOK and r.fixedOK and r.KL = [2,2]) then
            stats.fail := stats.fail + 1; Print("FAIL ", n, " ", i, " ", r, "\n");
          fi;
        fi;
        Add(out, [i, r]);
      od;
    od;
  od;
  Print("STATS ", n, " ", stats, "\n");
  return out;
end;;


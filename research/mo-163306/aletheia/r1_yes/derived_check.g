# Checks Theorem B of draft_2 (|M'| = |P'| is impossible for a witness) on all (P,N,M) with M ~= N
# (same IdGroup) at the given orders, and tabulates which configurations escape Theorems B and C.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

C4Kernels := function(P)
  local hom, A, gens, ords, C, c, choices, res, imgs, f, K, seen, tup;
  hom := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  A := Image(hom);
  if Exponent(A) < 4 then return []; fi;
  gens := IndependentGeneratorsOfAbelianGroup(A);
  ords := List(gens, Order);
  C := CyclicGroup(IsPcGroup, 4); c := MinimalGeneratingSet(C)[1];
  choices := List(ords, function(n) if n >= 4 then return [0..3]; elif n = 2 then return [0,2]; else return [0]; fi; end);
  res := []; seen := [];
  for tup in Cartesian(choices) do
    if ForAny(tup, x -> x mod 2 = 1) and not (List(tup, x -> (-x) mod 4) in seen) then
      Add(seen, tup);
      f := GroupHomomorphismByImages(A, C, gens, List(tup, x -> c^x));
      K := PreImage(hom, Kernel(f));
      Add(res, K);
    fi;
  od;
  return res;
end;;

KleinKernels := function(P)
  local hom, V, res, U;
  hom := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(P));
  V := Image(hom);
  res := [];
  for U in NormalSubgroups(V) do
    if Index(V, U) = 4 then Add(res, PreImage(hom, U)); fi;
  od;
  return res;
end;;

# Least k with |A : E + Omega_k(A)| = 2 (Lemma 4), A abelian, E <= A.
JumpK := function(A, E)
  local k;
  for k in [1..LogInt(Exponent(A),2)] do
    if Index(A, ClosureGroup(E, Omega(A, 2, k))) = 2 then return k; fi;
  od;
  return fail;
end;;

Stats := rec(pairs := 0, case1 := 0, case2 := 0, eqder := 0, eqder_c1 := 0, eqder_c2 := 0,
             esc_c1 := 0, esc_c2 := 0, esc_c2_Dcentral := 0, viol := 0, esc_list := []);;

CheckP := function(P, ord, id)
  local Ms, Ns, M, N, D, PD, idM, idN, G, hom, Q, Pd, k, A, E, cnt, cs, case;
  Ms := C4Kernels(P);
  if Ms = [] then return; fi;
  Ns := KleinKernels(P);
  Pd := DerivedSubgroup(P);
  for N in Ns do
    idN := IdGroup(N);
    for M in Ms do
      if AbelianInvariants(M) <> AbelianInvariants(N) then continue; fi;
      if IdGroup(M) <> idN then continue; fi;
      Stats.pairs := Stats.pairs + 1;
      D := Intersection(M, N);
      case := 1; if Index(P, D) = 16 then case := 2; fi;
      if case = 1 then Stats.case1 := Stats.case1 + 1; else Stats.case2 := Stats.case2 + 1; fi;
      if Size(DerivedSubgroup(M)) = Size(Pd) then
        Stats.eqder := Stats.eqder + 1;
        if case = 1 then Stats.eqder_c1 := Stats.eqder_c1 + 1; else Stats.eqder_c2 := Stats.eqder_c2 + 1; fi;
        # Theorem B prediction: the G_i^ab have |Omega_k| sizes (big, small, small).
        hom := NaturalHomomorphismByNormalSubgroup(P, Pd);
        A := Image(hom); E := Image(hom, N);
        k := JumpK(A, E);
        Q := NaturalHomomorphismByNormalSubgroup(P, N);
        G := List(Filtered(Elements(Image(Q)), g -> g <> One(Image(Q))), g -> PreImage(Q, Subgroup(Image(Q), [g])));
        cs := List(G, H -> Size(Omega(CommutatorFactorGroup(H), 2, k)));
        if k = fail or Length(Set(cs)) <> 2 or ForAny(G, H -> DerivedSubgroup(H) <> Pd) then
          Stats.viol := Stats.viol + 1; Print("VIOLATION ", [ord, id], "\n");
        fi;
      else
        if case = 1 then Stats.esc_c1 := Stats.esc_c1 + 1; else
          Stats.esc_c2 := Stats.esc_c2 + 1;
          if IsSubset(Centre(P), D) then Stats.esc_c2_Dcentral := Stats.esc_c2_Dcentral + 1; fi;
        fi;
        AddSet(Stats.esc_list, [ord, id, case]);
      fi;
    od;
  od;
end;;

RunOrders := function(orders)
  local ord, id;
  for ord in orders do
    for id in [1..NumberSmallGroups(ord)] do
      CheckP(SmallGroup(ord, id), ord, id);
    od;
    Print("after order ", ord, ": ", rec(pairs := Stats.pairs, case1 := Stats.case1, case2 := Stats.case2,
          eqder := Stats.eqder, eqder_c1 := Stats.eqder_c1, eqder_c2 := Stats.eqder_c2,
          escape_c1 := Stats.esc_c1, escape_c2 := Stats.esc_c2, escape_c2_Dcentral := Stats.esc_c2_Dcentral,
          violations := Stats.viol), "\n");
    Print("escaping groups (order,id,case) so far: ", Length(Stats.esc_list), "\n");
  od;
end;;

# Detail for Case-2 pairs escaping Theorems B and C.
Detail := [];;
CheckP2 := function(P, ord, id)
  local Ms, Ns, M, N, D, idN, Q, G, Pd, inv, sp;
  Ms := C4Kernels(P);
  if Ms = [] then return; fi;
  Ns := KleinKernels(P);
  Pd := DerivedSubgroup(P);
  for N in Ns do
    idN := IdGroup(N);
    for M in Ms do
      D := Intersection(M, N);
      if Index(P, D) <> 16 then continue; fi;
      if AbelianInvariants(M) <> AbelianInvariants(N) then continue; fi;
      if IdGroup(M) <> idN then continue; fi;
      if Size(DerivedSubgroup(M)) = Size(Pd) or IsSubset(Centre(P), D) then continue; fi;
      Q := NaturalHomomorphismByNormalSubgroup(P, N);
      G := List(Filtered(Elements(Image(Q)), g -> g <> One(Image(Q))), g -> PreImage(Q, Subgroup(Image(Q), [g])));
      inv := Subgroup(D, Filtered(Elements(D), x -> Order(x) <= 2)) = D;
      sp := Length(ComplementClassesRepresentatives(M, D)) > 0;
      Add(Detail, [ord, id, idN, Size(DerivedSubgroup(M)), Size(Pd), DerivedSubgroup(M) = DerivedSubgroup(N),
                   inv, sp, List(G, AbelianInvariants), List(G, H -> Number(H, x -> x^2 = One(P))), List(G, IdGroup)]);
    od;
  od;
end;;

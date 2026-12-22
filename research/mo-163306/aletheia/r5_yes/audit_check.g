SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CheckD8 := function()
  local D, s, X, gens, cos, n;
  D := DihedralGroup(8);
  s := CyclicGroup(2);
  X := DirectProduct(D, s);
  gens := GeneratorsOfGroup(s);
  cos := List(D, d -> DirectProductElement([d, gens[1]]));
  n := Number(cos, x -> x^2 = One(X));
  Print("D8-coset square-1 count=", n, " expect 6\n");
  if n <> 6 then Error("D8 count"); fi;
end;

CheckOrbit := function()
  local P, gens, a, b, u, v, N, M, D, tau, G1, orbD, orbM, gorb;
  P := AbelianGroup([4, 4, 2, 2]);
  gens := GeneratorsOfGroup(P);
  a := gens[1]; b := gens[2]; u := gens[3]; v := gens[4];
  N := Subgroup(P, [a, b]);
  M := Subgroup(P, [b, u, v]);
  D := Intersection(M, N);
  tau := GroupHomomorphismByImages(P, P, gens, [b, a, v, u*v]);
  if (IsBijective(tau) = false) or (Order(tau) <> 6) then Error("tau order"); fi;
  if Image(tau, N) <> N then Error("N not stable"); fi;
  G1 := Subgroup(P, [a, b, u]);
  gorb := Set([G1, Image(tau, G1), Image(tau, Image(tau, G1))]);
  orbD := Set([D, Image(tau, D), Image(tau, Image(tau, D))]);
  orbM := Set([M, Image(tau, M), Image(tau, Image(tau, M))]);
  Print("review-ex |tau|=", Order(tau),
        " orbitG=", Length(gorb),
        " orbitM=", Length(orbM), " orbitD=", Length(orbD),
        " P/M=", StructureDescription(P/M),
        " P/N=", StructureDescription(P/N),
        " MN=P=", ClosureGroup(M, N) = P, "\n");
  if Length(orbD) <> 2 then Error("D orbit"); fi;
  if Length(gorb) <> 3 then Error("G orbit"); fi;
end;

CheckQ := function()
  local Q, A, autos, axes, Om, pairs, o3, o6, bad, sig, ax, e, comps, fixed, W, hom, H;
  Q := AbelianGroup([4, 2, 2]);
  A := AutomorphismGroup(Q);
  autos := Elements(A);
  axes := [];
  for e in Q do
    if Order(e) = 4 then
      ax := Subgroup(Q, [e]);
      if (Size(Q/ax) = 4) and (Exponent(Q/ax) = 2) and (ForAll(axes, H -> H <> ax)) then
        Add(axes, ax);
      fi;
    fi;
  od;
  Om := Subgroup(Q, Filtered(Q, x -> Order(x) <= 2));
  pairs := 0; o3 := 0; o6 := 0; bad := 0;
  for sig in autos do
    for ax in axes do
      if Image(sig, ax) <> ax then continue; fi;
      hom := NaturalHomomorphismByNormalSubgroup(Q, ax);
      if Order(InducedAutomorphism(hom, sig)) <> 3 then continue; fi;
      pairs := pairs + 1;
      if Order(sig) = 3 then
        o3 := o3 + 1;
      elif Order(sig) = 6 then
        o6 := o6 + 1;
      else
        bad := bad + 1;
      fi;
      e := First(ax, x -> Order(x) = 2);
      if ForAny(Om, x -> x^(sig^3) <> x) then bad := bad + 1; continue; fi;
      comps := [];
      for W in Combinations(Filtered(Om, x -> x <> One(Q)), 2) do
        H := Subgroup(Q, W);
        if (Size(H) = 4) and (Intersection(H, Subgroup(Q, [e])) = TrivialSubgroup(Q))
           and (ForAll(comps, ax -> ax <> H)) then
          Add(comps, H);
        fi;
      od;
      fixed := Filtered(comps, W -> ForAll(W, x -> x^sig in W));
      if (Length(comps) <> 4) or (Length(fixed) <> 1) then
        Print("complement fail ", Length(comps), " ", Length(fixed), "\n");
        bad := bad + 1;
      fi;
    od;
  od;
  Print("Q-actions pairs=", pairs, " ord3=", o3, " ord6=", o6, " bad=", bad, " axes=", Length(axes), "\n");
  if (pairs <> 64) or (o3 <> 32) or (o6 <> 32) or (bad <> 0) then Error("Q census"); fi;
end;

CheckThm2 := function(ord)
  local nG, id, P, norms, Ns, Ms, N, M, D, a, j, y, z, reps, xs, ckN, ckM, bad, pairs, eq, x, c;
  nG := NrSmallGroups(ord); bad := 0; pairs := 0; eq := 0;
  for id in [1..nG] do
    P := SmallGroup(ord, id);
    norms := NormalSubgroups(P);
    Ns := Filtered(norms, N -> (Size(P/N) = 4) and (Exponent(P/N) = 2) and (IsCyclic(P/N) = false));
    Ms := Filtered(norms, M -> (Size(P/M) = 4) and IsCyclic(P/M));
    for N in Ns do
      for M in Ms do
        if ClosureGroup(M, N) <> P then continue; fi;
        D := Intersection(M, N);
        if (Size(P/D) <> 16) or (IsAbelian(D) = false) then continue; fi;
        pairs := pairs + 1;
        a := First(N, x -> (x^2 in D) = false);
        if a = fail then bad := bad + 1; continue; fi;
        j := 1;
        while Number(D, d -> (d*a^2)^(2^j) = One(P)) = 0 do j := j + 1; od;
        y := Number(D, d -> (d*a^2)^(2^j) = One(P));
        if (y <= 0) or (y <> 2^Valuation(y, 2)) then
          Print("Lemma1 fail ", ord, ",", id, " y=", y, "\n"); bad := bad + 1;
        fi;
        z := Number(D, d -> (d*a)^(2^j) = One(P));
        if z <> 0 then Print("z_j fail ", ord, ",", id, "\n"); bad := bad + 1; fi;
        reps := [];
        for x in M do
          if (x in D) = false then
            if ForAll(reps, c -> (x*c^(-1) in D) = false) then Add(reps, x); fi;
          fi;
        od;
        if Length(reps) <> 3 then
          Print("cosets ", ord, ",", id, " ", Length(reps), "\n"); bad := bad + 1; continue;
        fi;
        xs := List(reps, c -> Number(D, d -> (d*c)^(2^j) = One(P)));
        ckN := Number(N, x -> x^(2^j) = One(P));
        ckM := Number(M, x -> x^(2^j) = One(P));
        if (xs[1] = xs[2]) and (xs[2] = xs[3]) then
          eq := eq + 1;
          if ckM = ckN then
            Print("Thm2 COUNTEREXAMPLE ", ord, ",", id, " j=", j, " y=", y, " xs=", xs, "\n");
            bad := bad + 1;
          fi;
        fi;
      od;
    od;
  od;
  Print("order ", ord, " abelian-D Case2 pairs=", pairs, " equal-coset=", eq, " bad=", bad, "\n");
  if bad <> 0 then Error("thm2"); fi;
end;

CheckD8();
CheckOrbit();
CheckQ();
CheckThm2(32);
CheckThm2(64);
Print("AUDIT_CHECK_PASS\n");
QUIT;

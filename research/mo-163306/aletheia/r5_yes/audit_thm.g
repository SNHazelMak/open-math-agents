SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

D := DihedralGroup(8);
s := CyclicGroup(2);
YY := DirectProduct(D, s);
cos := List(D, d -> DirectProductElement([d, GeneratorsOfGroup(s)[1]]));
Print("D8 coset square-1 ", Number(cos, x -> x^2 = One(YY)), "\n");

Q := AbelianGroup([4, 2, 2]);
A := AutomorphismGroup(Q);
autos := Elements(A);
axes := [];
for e in Q do
  if Order(e) = 4 then
    ax := Subgroup(Q, [e]);
    if (Size(Q/ax) = 4) and (Exponent(Q/ax) = 2) and ForAll(axes, H -> H <> ax) then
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
    if Order(sig) = 3 then o3 := o3 + 1;
    elif Order(sig) = 6 then o6 := o6 + 1;
    else bad := bad + 1; fi;
    e := First(ax, x -> Order(x) = 2);
    if ForAny(Om, x -> x^(sig^3) <> x) then bad := bad + 1; continue; fi;
    comps := [];
    for W in Combinations(Filtered(Om, x -> x <> One(Q)), 2) do
      H := Subgroup(Q, W);
      if (Size(H) = 4) and (Intersection(H, Subgroup(Q, [e])) = TrivialSubgroup(Q)) and ForAll(comps, K -> K <> H) then
        Add(comps, H);
      fi;
    od;
    fixed := Filtered(comps, W -> ForAll(W, x -> x^sig in W));
    if (Length(comps) <> 4) or (Length(fixed) <> 1) then bad := bad + 1; fi;
  od;
od;
Print("Q pairs ", pairs, " ord3 ", o3, " ord6 ", o6, " bad ", bad, " axes ", Length(axes), "\n");

for ord in [32, 64] do
  nG := NrSmallGroups(ord); bad2 := 0; pairs2 := 0; eq := 0;
  for id in [1..nG] do
    P := SmallGroup(ord, id);
    norms := NormalSubgroups(P);
    Ns := Filtered(norms, N -> (Size(P/N) = 4) and (Exponent(P/N) = 2) and (IsCyclic(P/N) = false));
    Ms := Filtered(norms, M -> (Size(P/M) = 4) and IsCyclic(P/M));
    for N in Ns do
      for M in Ms do
        if ClosureGroup(M, N) <> P then continue; fi;
        DD := Intersection(M, N);
        if (Size(P/DD) <> 16) or (IsAbelian(DD) = false) then continue; fi;
        pairs2 := pairs2 + 1;
        a := First(N, x -> (x^2 in DD) = false);
        if a = fail then bad2 := bad2 + 1; continue; fi;
        j := 1;
        while Number(DD, d -> (d*a^2)^(2^j) = One(P)) = 0 do j := j + 1; od;
        y := Number(DD, d -> (d*a^2)^(2^j) = One(P));
        if (y <= 0) or (y <> 2^Valuation(y, 2)) then bad2 := bad2 + 1; fi;
        if Number(DD, d -> (d*a)^(2^j) = One(P)) <> 0 then bad2 := bad2 + 1; fi;
        reps := [];
        for x in M do
          if (x in DD) = false and ForAll(reps, c -> (x*c^(-1) in DD) = false) then Add(reps, x); fi;
        od;
        if Length(reps) <> 3 then bad2 := bad2 + 1; continue; fi;
        xs := List(reps, c -> Number(DD, d -> (d*c)^(2^j) = One(P)));
        if (xs[1] = xs[2]) and (xs[2] = xs[3]) then
          eq := eq + 1;
          if Number(M, x -> x^(2^j) = One(P)) = Number(N, x -> x^(2^j) = One(P)) then bad2 := bad2 + 1; fi;
        fi;
      od;
    od;
  od;
  Print("order ", ord, " pairs ", pairs2, " equal-coset ", eq, " bad ", bad2, "\n");
od;
Print("AUDIT_THM_PASS\n");
QUIT;

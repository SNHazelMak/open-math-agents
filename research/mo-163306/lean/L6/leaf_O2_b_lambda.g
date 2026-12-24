# L6 leaf_O2_b: screen of the group-theoretic part of Lemma Lambda (square-class map).
# Over Case-2 markings of order 64 and every normal H <= K with HN=P, P/H ~ C2^2, H cap N not <= D:
#  (S1) Psi_i := Phi(B_i) [B_i,G_i] G_i' <= A* := H cap D.
#  (S2) every g in G_i \ (K u B_i) has g^2 notin A*; every g in (G_i cap K)\B_i has g^2 in A*.
#  (S3) g -> g^2 mod Theta_i := [B_i,G_i] B_i^2 is constant on each coset gB_i.
#  (S4) g -> g^2 mod Psi_i is a homomorphism G_i/B_i -> B_i/Psi_i.
#  info: number of (marking,H,i) with y-class square in Psi_i (closure case) vs not.
SizeScreen([4000,24]);
LoadPackage("smallgrp");
start := Runtime();
markings := 0; bad := 0; hchecks := 0; yin := 0; yout := 0; oddv := 0;
for n in [64] do
  for k in [1..NrSmallGroups(n)] do
    if Runtime() - start > 420000 then Print("TIME GUARD at ", [n,k], "\n"); break; fi;
    P := SmallGroup(n, k);
    if IsAbelian(P) then continue; fi;
    nor := NormalSubgroups(P);
    Ms := Filtered(nor, X -> Index(P, X) = 4 and IsCyclic(P/X));
    Ns := Filtered(nor, X -> Index(P, X) = 4 and not IsCyclic(P/X));
    for M in Ms do for N in Ns do
      if Size(ClosureGroup(M, N)) <> n then continue; fi;
      markings := markings + 1;
      K := First(MaximalSubgroups(P), X -> IsSubset(X, M));
      D := Intersection(M, N);
      Gs := Filtered(MaximalSubgroups(P), X -> IsSubset(X, N));
      for H in Filtered(nor, X -> Index(P,X) = 4 and IsSubset(K, X) and not IsCyclic(P/X)
                 and Size(ClosureGroup(X, N)) = n) do
        F := Intersection(H, N);
        if IsSubset(D, F) then continue; fi;
        hchecks := hchecks + 1;
        As := Intersection(H, D);
        for G in Gs do
          B := Intersection(H, G);
          Th := NormalClosure(G, Group(Concatenation(GeneratorsOfGroup(CommutatorSubgroup(B, G)), List(Elements(B), b -> b^2)), One(P)));
          Psi := ClosureGroup(ClosureGroup(FrattiniSubgroup(B), CommutatorSubgroup(B, G)), DerivedSubgroup(G));
          if not IsSubset(As, Psi) then bad := bad + 1; Print("BAD S1 ", [n,k], "\n"); fi;
          reps := List(RightTransversal(G, B));
          vals := [];
          for r in reps do
            cos := List(Elements(B), b -> r*b);
            sq := List(cos, g -> g^2);
            # S2
            if r in K then
              if ForAny(sq, s -> not s in As) then bad := bad + 1; Print("BAD S2a ", [n,k], "\n"); fi;
            else
              if ForAny(sq, s -> s in As) then bad := bad + 1; Print("BAD S2b ", [n,k], "\n"); fi;
            fi;
            # S3
            if ForAny(sq, s -> not s/sq[1] in Th) then bad := bad + 1; Print("BAD S3 ", [n,k], "\n"); fi;
            Add(vals, [r, sq[1]]);
          od;
          # S4: homomorphism mod Psi
          for a in vals do for b in vals do
            c := First(vals, v -> (a[1]*b[1])/v[1] in B);
            if not (a[2]*b[2])/c[2] in Psi then bad := bad + 1; Print("BAD S4 ", [n,k], "\n"); fi;
          od; od;
          yv := First(vals, v -> v[1] in K and not v[1] in B);
          if yv[2] in Psi then yin := yin + 1; else yout := yout + 1; fi;
          xv := Filtered(vals, v -> not v[1] in K);
          if xv[1][2]/xv[2][2] in Psi then oddv := oddv + 1; fi;
        od;
      od;
    od; od;
  od;
  Print("order ", n, " (markings,H,yclass-sq-in-Psi,not,odd-value-equal,bad) = ", [markings, hchecks, yin, yout, oddv, bad], "\n");
od;
Print("DONE bad=", bad, " time=", Runtime()-start, "\n");
QUIT;

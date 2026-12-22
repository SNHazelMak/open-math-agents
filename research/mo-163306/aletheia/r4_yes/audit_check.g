SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Independent spot-check of the review's stronger wreath exclusion and Theorem 5's rank bound.
# Kernels are pulled back from the abelianization, so every abelian quotient marking is seen once.

Kernels := function(P, T)
  local f;
  f := NaturalHomomorphismByNormalSubgroup(P, DerivedSubgroup(P));
  return List(GQuotients(Image(f), T), q -> PreImage(f, Kernel(q)));
end;;

CheckWreath := function(X, label)
  local V, perm, W, P, Dp, a, ms, ns, midx, nidx, dX, ranks, bad, n;
  V := Group((1,2)(3,4), (1,3)(2,4));
  perm := Image(IsomorphismPermGroup(X));
  W := WreathProduct(perm, V);
  P := Image(IsomorphismPcGroup(W));
  if Size(P) <> 4*Size(X)^4 then
    Print("FAIL size ", label, "\n");
    return;
  fi;
  a := Size(X)/Size(DerivedSubgroup(X));
  dX := RankPGroup(X);
  Dp := DerivedSubgroup(P);
  ms := Kernels(P, CyclicGroup(4));
  ns := Kernels(P, ElementaryAbelianGroup(4));
  midx := Collected(List(ms, M -> Index(Dp, DerivedSubgroup(M))));
  nidx := Collected(List(ns, N -> Index(Dp, DerivedSubgroup(N))));
  ranks := Collected(List(ms, M -> RankPGroup(M)));
  bad := Filtered(ns, N -> Index(Dp, DerivedSubgroup(N)) < 8);
  Print(label, " |X|=", Size(X), " dX=", dX, " a=", a, " |P|=", Size(P),
        " |P'|=", Size(Dp), " #M=", Length(ms), " #N=", Length(ns), "\n");
  Print("  M derived-index ", midx, " M ranks ", ranks, " N derived-index ", nidx, "\n");
  if Length(ms) > 0 and (not ForAll(ms, M -> Index(Dp, DerivedSubgroup(M)) = 4)) then
    Print("  FAIL M index not 4\n");
  fi;
  if Length(ms) > 0 and (not ForAll(ms, M -> RankPGroup(M) <= dX+4)) then
    Print("  FAIL rank bound d(M)>d(X)+4\n");
  fi;
  if Length(ms) > 0 and Length(bad) > 0 then
    Print("  FAIL ", Length(bad), " Klein kernels with [P':N']<8 while a C4-kernel exists\n");
  elif Length(ms) = 0 and Length(bad) > 0 then
    Print("  NOTE no C4-kernel, but ", Length(bad), " Klein kernels have index <8 (bound needs a>=4)\n");
  fi;
  # Derived orders themselves, not just indices: every M' strictly larger than every N'.
  if Length(ms) > 0 and Length(ns) > 0 then
    if not ForAll(ms, M -> ForAll(ns, N -> Size(DerivedSubgroup(M)) > Size(DerivedSubgroup(N)))) then
      Print("  FAIL some |M'| <= |N'|\n");
    else
      Print("  OK |M'| > |N'| for every pair\n");
    fi;
  fi;
end;;

# Proposition 9, rebuilt from the presentation rather than the draft script's IdGroup path.
Prop9 := function()
  local F, i, j, k, t, rels, G, iso, P, g, tau, N, C4, c, f, M, Gs;
  F := FreeGroup("i","j","k","t");
  i := F.1; j := F.2; k := F.3; t := F.4;
  rels := [i^4, i^2/j^2, j^-1*i*j*i, k^4, t^4, t^-1*k*t*k,
           Comm(i,k), Comm(i,t), Comm(j,k), Comm(j,t)];
  G := F/rels;
  iso := IsomorphismPcGroup(G);
  P := Image(iso);
  g := List(GeneratorsOfGroup(G), x -> Image(iso, x));
  tau := GroupHomomorphismByImages(P, P, g, [g[2], g[1]*g[2], g[3], g[4]]);
  if not (IsBijective(tau) and Order(tau) = 3) then
    Print("FAIL Prop9 tau\n"); return;
  fi;
  N := Subgroup(P, [g[1]^2, g[3], g[4]]);
  if not (Image(tau, N) = N and IdGroup(P/N) = [4,2]) then
    Print("FAIL Prop9 N ", IdGroup(P/N), "\n"); return;
  fi;
  C4 := CyclicGroup(IsPcGroup, 4);
  c := MinimalGeneratingSet(C4)[1];
  f := GroupHomomorphismByImages(P, C4, g, [c^2, One(C4), One(C4), c]);
  if not IsGroupHomomorphism(f) then
    # GroupHomomorphismByImages returns fail if relations are not respected.
    Print("FAIL Prop9 F not a homomorphism\n"); return;
  fi;
  M := Kernel(f);
  Gs := Filtered(MaximalSubgroups(P), X -> IsSubset(X, N));
  Print("Prop9 |P|=", Size(P), " IdP=", IdGroup(P), " IdM=", IdGroup(M), " IdN=", IdGroup(N), "\n");
  Print("  MN=P ", Size(ClosureGroup(M,N))=Size(P), " moved ", Image(tau,M)<>M,
        " |M'|,|N'| ", [Size(DerivedSubgroup(M)), Size(DerivedSubgroup(N))], "\n");
  Print("  ab ", [AbelianInvariants(M), AbelianInvariants(N)],
        " Z ", [AbelianInvariants(Centre(M)), AbelianInvariants(Centre(N))], "\n");
  Print("  Gi ids ", List(Gs, IdGroup), " nGi ", Length(Gs), "\n");
  if not (Size(DerivedSubgroup(M))=2 and Size(DerivedSubgroup(N))=2
          and AbelianInvariants(M)=[2,2,4] and AbelianInvariants(N)=[2,2,4]
          and AbelianInvariants(Centre(M))=[2,4]
          and AbelianInvariants(Centre(N))=[2,2,2]
          and Length(Gs)=3 and Length(Set(List(Gs, IdGroup)))=1) then
    Print("FAIL Prop9 invariants\n");
  else
    Print("  OK Prop9\n");
  fi;
end;;

# Lemma 7 spot-check: in C4 x A4 acting on a small U, z^2 centralizes M iff it centralizes U,
# and the commutator containment forces P'=N'.
Lemma7spot := function()
  local H, z, V, c, U, autos, h, S, p, P, B, zz, VV, N, M, nchecked;
  H := SmallGroup(48, 30); # may or may not be C4 x A4; detect
  Print("H48_30 structure ", StructureDescription(H), "\n");
  H := SmallGroup(48, 31);
  Print("H48_31 structure ", StructureDescription(H), "\n");
  nchecked := 0;
  for U in [SmallGroup(8,3), SmallGroup(8,4), SmallGroup(16,2)] do
    for h in AllHomomorphismClasses(H, AutomorphismGroup(U)) do
      S := SemidirectProduct(H, h, U);
      p := Embedding(S, 1);
      c := Image(p, First(H, x -> Order(x)=3));
      V := Image(p, DerivedSubgroup(H));
      z := First(Centre(H), x -> Order(x)=4);
      if z = fail then continue; fi;
      z := Image(p, z);
      B := Image(Embedding(S, 2));
      P := SylowSubgroup(S, 2);
      N := ClosureGroup(B, z);
      M := ClosureGroup(B, V);
      if not (IsNormal(P, N) and Index(P, N)=4 and IdGroup(P/N)=[4,2]) then
        continue;
      fi;
      nchecked := nchecked+1;
      # z^2 centralizes M iff it centralizes U=B, since it centralizes V.
      if (z^2 in Centralizer(P, B)) <> (z^2 in Centralizer(P, M)) then
        Print("FAIL Lemma7 centralizer equivalence |U|=", Size(U), "\n");
      fi;
      # If the commutator containment holds, P' = N'.
      if IsSubset(DerivedSubgroup(N), CommutatorSubgroup(B, V)) then
        if DerivedSubgroup(P) <> DerivedSubgroup(N) then
          Print("FAIL Lemma7 part 3 |U|=", Size(U), "\n");
        fi;
      fi;
      # Coset: z^2 not in B=D, and z^2 in N, order 2, square of an element of N outside N's Frattini? 
      if not (Order(z^2)=2 and z^2 in N and not z^2 in B) then
        Print("FAIL z^2 placement |U|=", Size(U), "\n");
      fi;
    od;
  od;
  Print("Lemma7 spot-checks ", nchecked, "\n");
end;;

Prop9();
CheckWreath(CyclicGroup(2), "C2");
CheckWreath(CyclicGroup(4), "C4");
CheckWreath(CyclicGroup(8), "C8");
CheckWreath(AbelianGroup([4,2]), "C4xC2");
CheckWreath(DihedralGroup(8), "D8");
CheckWreath(SmallGroup(16,3), "SG16_3");
CheckWreath(SmallGroup(16,4), "SG16_4");
CheckWreath(SmallGroup(16,6), "SG16_6");
Lemma7spot();
Print("AUDIT CHECK DONE\n");
QUIT;

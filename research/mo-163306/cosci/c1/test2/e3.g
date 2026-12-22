# E3: "pinning" test. For each Case-2 marking (M ~ N, N nonabelian) at order n, and each overgroup G = G_v,
# S(G) = C4-kernels L of G such that some index-2 A <= G with A ~ N has L not in A and L ~ a maximal subgroup of A.
# Pinning(G): all members of S(G) are isomorphic.  tau-pinning: members with equal transfer triple are isomorphic.
Read("cosci/c1/test2/lib.g");;
if not IsBound(lo) then lo := 1; fi;
if not IsBound(hi) then hi := 100000; fi;
if not IsBound(tlimit) then tlimit := 780000; fi;
R := rec(marks := 0, overgroups := 0, pinned := 0, tauPinned := 0, HinS := 0, sizeS := [], nTypes := [],
         HvAllIso := 0, tauMarkedEqual := 0, ex := []);;
start := Runtime();;
for i in [lo..Minimum(hi, NumberSmallGroups(n))] do
  P := SmallGroup(n, i);
  if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), a -> a mod 4 = 0) then continue; fi;
  for mk in Case2Marks(P) do
    M := mk[1]; N := mk[2]; G := mk[3];
    if IsAbelian(N) or IdGroup(M) <> IdGroup(N) then continue; fi;
    R.marks := R.marks + 1;
    idN := IdGroup(N);
    H := List(G, g -> Intersection(g, M));
    if Length(Set(H, IdGroup)) = 1 then R.HvAllIso := R.HvAllIso + 1; fi;
    taus := [];
    for v in [1..3] do
      R.overgroups := R.overgroups + 1;
      As := Filtered(MaximalSubgroups(G[v]), A -> IdGroup(A) = idN);
      mx := List(As, A -> Set(MaximalSubgroups(A), IdGroup));
      S := Filtered(EvKernelsToC4(G[v]), L -> ForAny([1..Length(As)], k -> not IsSubset(As[k], L) and IdGroup(L) in mx[k]));
      ty := Set(S, IdGroup);
      Add(R.sizeS, Length(S)); Add(R.nTypes, Length(ty));
      if Length(ty) = 1 then R.pinned := R.pinned + 1; fi;
      if IdGroup(H[v]) in ty then R.HinS := R.HinS + 1; fi;
      tl := List(S, L -> [TrT(G[v], L), IdGroup(L)]);
      if ForAll(Set(tl, x -> x[1]), tau -> Length(Set(Filtered(tl, x -> x[1] = tau), x -> x[2])) = 1) then
        R.tauPinned := R.tauPinned + 1;
      fi;
      Add(taus, TrT(G[v], H[v]));
      if Length(R.ex) < 6 and Length(ty) > 1 then Add(R.ex, [i, v, IdGroup(G[v]), IdGroup(H[v]), Collected(List(tl, x -> x[2]))]); fi;
    od;
    if Length(Set(taus)) = 1 then R.tauMarkedEqual := R.tauMarkedEqual + 1; fi;
  od;
  if Runtime() - start > tlimit then Print("partial through ", i, "\n"); break; fi;
od;
R.sizeS := Collected(R.sizeS); R.nTypes := Collected(R.nTypes);
Print("ORDER ", n, " range ", lo, "..", hi, " time ", Runtime() - start, "\n");
Print(R, "\n");
QUIT;

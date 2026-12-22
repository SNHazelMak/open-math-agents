# E5: general pinning test over ALL groups G of order n (globals n, lo, hi). For each isomorphism type T of an
# index-2 subgroup of G: S_T(G) = C4-kernels L with some index-2 A ~ T, L not in A, L ~ a maximal subgroup of A.
# Count (G,T) with S_T nonempty, and those where S_T has >= 2 isomorphism types (pinning failures).
Read("cosci/c1/test2/lib.g");;
if not IsBound(lo) then lo := 1; fi;
if not IsBound(hi) then hi := 100000; fi;
if not IsBound(tlimit) then tlimit := 780000; fi;
R := rec(pairs := 0, fail := 0, failNonab := 0, ex := [], tauFail := 0, tauEx := [], abFail := 0, abEx := []);;
start := Runtime();;
for i in [lo..Minimum(hi, NumberSmallGroups(n))] do
  G := SmallGroup(n, i);
  if not ForAny(AbelianInvariants(G), a -> a mod 4 = 0) then continue; fi;
  Ls := EvKernelsToC4(G);
  ms := MaximalSubgroups(G);
  ids := List(ms, IdGroup);
  mx := List(ms, A -> Set(MaximalSubgroups(A), IdGroup));
  for T in Set(ids) do
    ks := Filtered([1..Length(ms)], k -> ids[k] = T);
    S := Filtered(Ls, L -> ForAny(ks, k -> not IsSubset(ms[k], L) and IdGroup(L) in mx[k]));
    if S = [] then continue; fi;
    R.pairs := R.pairs + 1;
    ty := Set(S, IdGroup);
    tl := List(S, L -> [TrT(G, L), IdGroup(L)]);
    if not ForAll(Set(tl, x -> x[1]), tau -> Length(Set(Filtered(tl, x -> x[1] = tau), x -> x[2])) = 1) then
      R.tauFail := R.tauFail + 1; if Length(R.tauEx) < 8 then Add(R.tauEx, [i, T, Collected(tl)]); fi;
    fi;
    if not ForAll(Set(tl, x -> x[1][1]), ab -> Length(Set(Filtered(tl, x -> x[1][1] = ab), x -> x[2])) = 1) then
      R.abFail := R.abFail + 1; if Length(R.abEx) < 8 then Add(R.abEx, [i, T, Collected(tl)]); fi;
    fi;
    if Length(ty) > 1 then
      R.fail := R.fail + 1;
      if not IsAbelian(Group(GeneratorsOfGroup(G))) and IdGroup(SmallGroup(T)) = T and not IsAbelian(SmallGroup(T)) then
        R.failNonab := R.failNonab + 1;
      fi;
      if Length(R.ex) < 8 then Add(R.ex, [i, T, ty]); fi;
    fi;
  od;
  if Runtime() - start > tlimit then Print("partial through ", i, "\n"); break; fi;
od;
Print("ORDER ", n, " range ", lo, "..", hi, " time ", Runtime() - start, "\n");
Print(R, "\n");
QUIT;



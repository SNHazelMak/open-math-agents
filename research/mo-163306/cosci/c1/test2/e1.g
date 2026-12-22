# E1/E2: sweep Case-2 markings at order n (globals: n, lo, hi, tlimit ms). Run from mo-163306.
Read("cosci/c1/test2/lib.g");;
if not IsBound(lo) then lo := 1; fi;
if not IsBound(hi) then hi := 100000; fi;
if not IsBound(tlimit) then tlimit := 780000; fi;
R := rec(marks := 0, mackeyChecked := 0, mackeyFail := 0,
         sym := 0, symMN := 0, symSep := rec(), symEx := [],
         wit := 0, witAbEq := 0, witT4eq := 0, witT2eq := 0, witMarkedSep := 0, witMarkedOddSame := 0,
         witEx := []);;
Bump := function(r, key) if IsBound(r.(key)) then r.(key) := r.(key) + 1; else r.(key) := 1; fi; end;;
start := Runtime();;
for i in [lo..Minimum(hi, NumberSmallGroups(n))] do
  P := SmallGroup(n, i);
  if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), a -> a mod 4 = 0) then continue; fi;
  for mk in Case2Marks(P) do
    M := mk[1]; N := mk[2]; G := mk[3];
    if IsAbelian(N) or IsAbelian(M) then continue; fi;
    R.marks := R.marks + 1;
    if R.mackeyChecked < 300 then
      R.mackeyChecked := R.mackeyChecked + 1;
      if not ForAll(G, g -> MackeyCheck(P, M, g)) then R.mackeyFail := R.mackeyFail + 1; fi;
    fi;
    idG := List(G, IdGroup);
    mIso := IdGroup(M) = IdGroup(N);
    if Length(Set(idG)) = 1 then
      R.sym := R.sym + 1;
      if mIso then R.symMN := R.symMN + 1; Print("!!! WITNESS ", n, " ", i, "\n"); fi;
      # what separates M from N in a symmetric configuration?
      key := Concatenation("ab", String(AbelianInvariants(M) = AbelianInvariants(N)),
               "_der", String(AbelianInvariants(DerivedSubgroup(M)) = AbelianInvariants(DerivedSubgroup(N))),
               "_T2", String(T2(M) = T2(N)), "_T4", String(T4(M) = T4(N)),
               "_TrPM~TrPN", String(TrT(P, M) = TrT(P, N)));
      Bump(R.symSep, key);
      if Length(R.symEx) < 10 then Add(R.symEx, [i, IdGroup(M), IdGroup(N), idG[1], key]); fi;
    elif mIso then
      R.wit := R.wit + 1;
      if Length(Set(G, AbelianInvariants)) = 1 then
        R.witAbEq := R.witAbEq + 1;
        t4 := List(G, T4); t2 := List(G, T2);
        if Length(Set(t4)) = 1 then R.witT4eq := R.witT4eq + 1; fi;
        if Length(Set(t2)) = 1 then R.witT2eq := R.witT2eq + 1; fi;
        H := List(G, g -> Intersection(g, M));
        marked := List([1..3], v -> [TrT(G[v], H[v]), TrT(M, H[v])]);
        if Length(Set(marked)) > 1 then R.witMarkedSep := R.witMarkedSep + 1; fi;
        odd := First([1..3], v -> Number(idG, x -> x = idG[v]) = 1);
        if odd <> fail and Number(marked, x -> x = marked[odd]) = 1 then R.witMarkedOddSame := R.witMarkedOddSame + 1; fi;
        if Length(R.witEx) < 8 then Add(R.witEx, [i, idG, List(H, IdGroup), marked]); fi;
      fi;
    fi;
  od;
  if Runtime() - start > tlimit then Print("partial through ", i, "\n"); break; fi;
od;
Print("ORDER ", n, " range ", lo, "..", hi, " time ", Runtime() - start, "\n");
Print(R, "\n");
QUIT;

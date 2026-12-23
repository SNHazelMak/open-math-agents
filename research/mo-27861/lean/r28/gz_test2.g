GoodCyc := function(P, p)
  local N, A, g, k, Nm, res;
  res := [];
  for N in NormalSubgroups(P) do
    if N = P then continue; fi;
    if not IsCyclic(P/N) then continue; fi;
    if not IsSubset(N, Centralizer(P, N)) then
      # C_P(N) not in N
      Add(res, ["cent", Index(P,N)]); continue;
    fi;
    A := Centre(N);
    k := Index(P, N);
    g := First(P, x -> Order(NaturalHomomorphismByNormalSubgroup(P,N)(x)) = k);
    Nm := List(GeneratorsOfGroup(A), a -> Product(List([0..k-1], i -> a^(g^i))));
    if ForAll(Nm, x -> x = One(P)) then Add(res, ["good", k]); fi;
  od;
  return res;
end;
RunT := function(p, nmax)
  local n, i, P, r, cnt, fails, d, z2;
  for n in [3..nmax] do
    cnt := 0; fails := 0;
    for i in [1..NrSmallGroups(p^n)] do
      P := SmallGroup(p^n, i);
      if IsAbelian(P) or Size(Centre(P)) <> p then continue; fi;
      cnt := cnt + 1;
      r := GoodCyc(P, p);
      if not ForAny(r, x -> x[1] = "good" or (x[1]="cent" and x[2]=p)) then
        fails := fails + 1;
        Print("FAIL ", [p,n,i], " ", r, " ", StructureDescription(P), "\n");
      fi;
      if not ForAny(r, x -> x[1] = "good" and x[2]=p) and not ForAny(r, x -> x[1]="cent" and x[2]=p) then
        Print("  nonmax-needed ", [p,n,i], " ", r, "\n");
      fi;
    od;
    Print("p=",p," n=",n," groups=",cnt," fails=",fails,"\n");
  od;
end;
RunT(2, 7);
RunT(3, 6);
RunT(5, 5);
QUIT;

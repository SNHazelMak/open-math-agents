SizeScreen([4000,24]);
LoadPackage("smallgrp");
Chk := function(n, i)
  local P, N, M, D, reps, G, z, qs, inv, x;
  P := SmallGroup(n, i);
  N := First(NormalSubgroups(P), H -> Index(P, H) = 4 and IdSmallGroup(P/H) = [4, 2]);
  M := fail;
  if N <> fail then
    M := First(NormalSubgroups(P), H -> Index(P, H) = 4 and IdSmallGroup(P/H) = [4, 1]
          and IdSmallGroup(H) = IdSmallGroup(N) and H <> N);
  fi;
  if M = fail then Print("skip ", n, " ", i, "\n"); return; fi;
  D := Intersection(M, N);
  reps := [];
  for x in Elements(P) do
    if not x in N and Order(x) * Order(N) <> 0 then
      # coset representative of order 2 in P/N
    fi;
  od;
  G := [];
  for x in Elements(P) do
    if not x in N then
      if (x^2) in N and not x in N then
        if not ForAny(G, H -> x in H) and Index(P, ClosureGroup(N, x)) = 2 then
          Add(G, ClosureGroup(N, x));
        fi;
      fi;
    fi;
  od;
  z := First(Elements(Centre(N)), y -> Order(y) = 2 and not y in D);
  if z = fail then Print("noesc ", n, " ", i, "\n"); return; fi;
  qs := List(G, H -> Number(Elements(H), x -> x^2 = z));
  inv := List(G, H -> Number(Elements(H), x -> Order(x) = 2));
  Print("id ", n, " ", i, " q ", qs, " inv ", inv, " nG ", Length(G), "\n");
end;
Chk(128, 696);
Chk(128, 560);
Chk(128, 545);
Chk(128, 1044);
QUIT;

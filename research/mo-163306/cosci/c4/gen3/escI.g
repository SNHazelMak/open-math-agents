SizeScreen([4000,24]);
LoadPackage("smallgrp");
Om1 := function(X)
  local z;
  z := Centre(X);
  return Subgroup(X, Filtered(Elements(z), x -> Order(x) <= 2));
end;
Tgens := function(X)
  return Filtered(Elements(X), x -> Order(x) = 2);
end;
Chk := function(n, i)
  local P, N, M, D, G, I, dims, v, A, W, ims;
  P := SmallGroup(n, i);
  N := First(NormalSubgroups(P), H -> Index(P, H) = 4 and IdSmallGroup(P/H) = [4, 2]);
  if N = fail then Print("noN ", n, " ", i, "\n"); return; fi;
  M := First(NormalSubgroups(P), H -> Index(P, H) = 4 and IdSmallGroup(P/H) = [4, 1]
        and IdSmallGroup(H) = IdSmallGroup(N) and H <> N);
  if M = fail then Print("noM ", n, " ", i, "\n"); return; fi;
  D := Intersection(M, N);
  G := List(Filtered(Elements(P), x -> not x in N and Order(x*N) = 2),
            v -> ClosureGroup(N, v));
  G := Set(G);
  I := Om1(Subgroup(P, Tgens(D)));
  dims := List(G, H -> Dimension(VectorSpace(GF(2),
    List(GeneratorsOfGroup(CommutatorSubgroup(I, H)), x -> x))));
  # fallback if I trivial
  W := Om1(Centre(N));
  ims := List(G, H -> Size(CommutatorSubgroup(W, H)));
  Print("id ", n, " ", i, " |I| ", Size(I), " IcentralD ", IsCentral(D, I),
        " commdims ", dims, " |[W,Gv]| ", ims,
        " CeqZ ", Centralizer(P, N) = Centre(N), "\n");
end;
Chk(128, 545);
Chk(128, 560);
Chk(128, 696);
Chk(128, 1044);
QUIT;

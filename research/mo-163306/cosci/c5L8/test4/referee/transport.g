SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("../pk.g");;
Read("../survey_idx4.g");;

vval := function(pf, v)
  return First(pf.pts, q -> q[1] = v)[2];
end;
CheckOne := function(P, N, G)
  local R, W, rb, p1, p2, i, phi, K, w, bad, z, x, v;
  R := Omega(Centre(P), 2, 1);
  W := Omega(Centre(N), 2, 1);
  if not (IsSubset(N, R) and IsSubset(W, R) and
          Size(W) = 2 * Size(R) and
          ForAll(G, X -> Intersection(W, Centre(X)) = R)) then return 0; fi;
  bad := 0;
  rb := EBasis(R);
  z := First(AsList(W), q -> not q in R);
  x := List(G, X -> First(GeneratorsOfGroup(X), q -> not q in N));
  if Size(Subgroup(R, List(x, q -> Comm(z, q)))) <> 4 then
    Print("FAIL commutator plane in ", IdGroup(P), "\n"); bad := bad + 1;
  fi;
  for i in [2,3] do
    phi := IsomorphismGroups(G[1], G[i]);
    if phi = fail then
      Print("FAIL isomorphism ", IdGroup(P), "\n"); bad := bad + 1; continue;
    fi;
    if Image(phi, R) <> R then
      Print("FAIL L3 R not characteristic ", IdGroup(P), "\n"); bad := bad + 1;
    fi;
    p1 := PacketFn(G[1], R, rb); p2 := PacketFn(G[i], R, rb);
    if p1.zero <> p2.zero then
      Print("FAIL L3 zero packet ", IdGroup(P), "\n"); bad := bad + 1;
    fi;
    for v in Vecs(Length(rb)) do
      K := Image(phi, KerL(R, rb, v));
      w := First(Vecs(Length(rb)), u -> KerL(R, rb, u) = K);
      if w = fail or vval(p1, v) <> vval(p2, w) then
        Print("FAIL L3 labelled transport ", IdGroup(P), " v=", v, "\n");
        bad := bad + 1;
      fi;
    od;
  od;
  return bad;
end;

RunTransport := function(n, rng)
  local i, P, L, N, G, seen, bad, ids, q;
  bad := 0; seen := 0;
  for i in rng do
    P := SmallGroup(n, i);
    if IsAbelian(P) or RankPGroup(P) < 3 then continue; fi;
    L := Idx4(P);
    for N in L[2] do
      if not ForAny(L[1], M -> Size(ClosureGroup(M, N)) = n) then continue; fi;
      G := List(MaximalSubgroups(P/N), H ->
        PreImage(NaturalHomomorphismByNormalSubgroup(P,N), H));
      ids := List(G, IdGroup);
      if not (ids[1] = ids[2] and ids[2] = ids[3]) then continue; fi;
      q := CheckOne(P, N, G);
      bad := bad + q;
      seen := seen + 1;
    od;
  od;
  Print("TRANSPORT ", n, " isomorphic triples=", seen, " bad=", bad, "\n");
  return bad;
end;

bad := RunTransport(128, [1..2328]);;
bad := bad + RunTransport(256, [1,41..56081]);;
Print("TRANSPORT total bad=", bad, "\n");
QUIT;

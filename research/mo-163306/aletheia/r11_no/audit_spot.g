SizeScreen([3000,24]);
Check := function(dim, maps, label)
  local w, p0, profiles, q, third, n, hyp, diffs, ok, svecs, sdim, L;
  w := GF(2)^dim;
  Print(label, " maps ", Length(maps), "\n");
  p0 := maps[1]; profiles := []; n := 0;
  for q in maps do
    if p0*q <> q*p0 then continue; fi;
    third := p0+q+p0*q;
    if RankMat(third) <> RankMat(p0) then continue; fi;
    n := n+1;
    diffs := [p0, q, third];
    L := RankMat(Concatenation(diffs));
    for hyp in Subspaces(w, dim-1) do
      ok := true;
      for a in diffs do
        if ForAny(BasisVectors(Basis(hyp)), v -> not (v*a) in hyp) then ok := false; break; fi;
        if ForAll(Elements(hyp), v -> IsZero(v*a)) then ok := false; break; fi;
      od;
      if not ok then continue; fi;
      svecs := [];
      for a in diffs do
        Append(svecs, List(BasisVectors(Basis(hyp)), v -> v*a));
      od;
      sdim := Dimension(Subspace(w, svecs));
      AddSet(profiles, [RankMat(p0), L, sdim, RankMat(p0*q)]);
    od;
  od;
  Print(label, " partners ", n, " invariant faithful profiles [r,dimL,dimS,rank pr] ", profiles, "\n");
end;

mats4 := List(Tuples(Elements(GF(2)^4), 4), r -> TransposedMat(r));
z4 := NullMat(4,4,GF(2));
Check(4, Filtered(mats4, m -> m*m=z4 and RankMat(m)=1), "dim4-r1");
Check(4, Filtered(mats4, m -> m*m=z4 and RankMat(m)=2), "dim4-r2");

w := GF(2)^5; nz := Filtered(Elements(w), v -> not IsZero(v));
maps := [];
for u in nz do for lam in nz do
  if not IsZero(u*TransposedMat([lam])) then continue; fi;
  Add(maps, TransposedMat([lam])*[u]);
od; od;
Check(5, maps, "dim5-r1");

H := AbelianGroup([4,2,2]); K := Group(H.1^2, H.2);
maxes := Filtered(MaximalSubgroups(H), M -> IsSubgroup(M, K));
Print("square orders ", Collected(List(maxes, M -> Size(SubgroupNC(H, List(M, x -> x^2))))),
      " Omega ", Number(maxes, M -> ForAll(M, x -> Order(x)<=2)), "\n");

bad := 0; n := 0;
for id in [1..NumberSmallGroups(16)] do
  G := SmallGroup(16, id);
  for h in G do for f in G do
    if not IsCentral(G, Comm(f,h)) then continue; fi;
    n := n+1;
    if (h*f)^2 <> h^2*f^2*Comm(f,h)^f then bad := bad+1; fi;
  od; od;
od;
Print("product-square ", n, " bad ", bad, "\n");

Y := AbelianGroup([4,4,2,2]); bad := 0; n := 0;
for x in Y do
  if Order(x)>2 then continue; fi;
  for s in Y do n := n+1; if Order(x*s^2)>2 then bad := bad+1; fi; od;
od;
Print("exp4 ", n, " bad ", bad, "\n");
Print("DONE\n");
QUIT;

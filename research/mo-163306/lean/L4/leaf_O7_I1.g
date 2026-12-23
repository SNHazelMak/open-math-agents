# L4 leaf_O7: screen the local centraliser bookkeeping of Lemma I.1 (leaf_O7_draft.md, section 3).
# Setting (abstracted from G_v in Case I): Z(G) = R elementary; u, w in G with u^2, w^2 in R,
# [u,G], [w,G] <= R, |G:C(u)| = |G:C(w)| = 2, C(u) <> C(w); N2 = C(u) meet C(w);
# hypothesis C_G(N2) = R<u,w> of order 4|R|.  Claims:
#   (a) C_G(C(u)) = R<u>;   (b) C_G(J) = R<uw> if [u,g] = [w,g] for g outside C(u) and C(w),
#       and C_G(J) = R otherwise, where J is the third subgroup between N2 and G.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

Screen := function(n, cap)
  local hom, st, id, G, R, A, cand, u, w, Cu, Cw, N2, S, J, g, zu, zw, CJ, clock, gens;
  st := [0, 0, 0, 0]; clock := Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime() - clock > cap then break; fi;
    G := SmallGroup(n, id);
    R := Centre(G);
    if IsAbelian(G) or not IsElementaryAbelian(R) then continue; fi;
    st[1] := st[1] + 1;
    hom := NaturalHomomorphismByNormalSubgroup(G, R);
    A := Filtered(AsList(PreImage(hom, Centre(Image(hom)))),
           x -> x^2 in R and Index(G, Centralizer(G, x)) = 2);
    # one representative per coset of R
    cand := [];
    for u in A do
      if ForAll(cand, c -> not c * u^-1 in R) then Add(cand, u); fi;
    od;
    for u in cand do for w in cand do
      Cu := Centralizer(G, u); Cw := Centralizer(G, w);
      if Cu = Cw then continue; fi;
      N2 := Intersection(Cu, Cw);
      S := ClosureGroup(R, [u, w]);
      if Size(S) <> 4 * Size(R) or Centralizer(G, N2) <> S then continue; fi;
      st[2] := st[2] + 1;
      Assert(0, Centralizer(G, Cu) = ClosureGroup(R, u));
      g := First(GeneratorsOfGroup(G), x -> not x in Cu and not x in Cw);
      if g = fail then
        g := First(AsList(G), x -> not x in Cu and not x in Cw);
      fi;
      zu := Comm(u, g); zw := Comm(w, g);
      J := First(MaximalSubgroups(G), X -> IsSubgroup(X, N2) and X <> Cu and X <> Cw);
      CJ := Centralizer(G, J);
      if zu = zw then
        st[3] := st[3] + 1;
        Assert(0, CJ = ClosureGroup(R, u * w));
      else
        st[4] := st[4] + 1;
        Assert(0, CJ = R);
      fi;
    od; od;
  od;
  return st;
end;;

Print("order 32 [groups, configs, z=z', z<>z']: ", Screen(32, 120000), "\n");
Print("order 64: ", Screen(64, 240000), "\n");
Print("order 128 (capped prefix): ", Screen(128, 150000), "\n");
QUIT;

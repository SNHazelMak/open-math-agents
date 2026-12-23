# L3 leaf_O7: check the CD inheritance lemma used in leaf_O7_draft.md (Lemma N1):
#   if H is a CD member of G and A is a CD member of H, then A is a CD member of G,
#   and H is the greatest member of its own CD lattice (m(H) = |H||Z(H)|).
# Also check the commutator-iterate rule identity of Lemma N2 on random data is not needed (pure algebra).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

CDData := function(G)
  local subs, wts, m, mem;
  subs := List(ConjugacyClassesSubgroups(G), Representative);
  subs := Concatenation(List(subs, S -> AsList(ConjugacyClassSubgroups(G, S))));
  wts := List(subs, A -> Size(A) * Size(Centralizer(G, A)));
  m := Maximum(wts);
  mem := subs{Filtered([1..Length(subs)], i -> wts[i] = m)};
  return rec(m := m, mem := mem);
end;;

CheckInherit := function(n, cap)
  local st, id, G, cd, H, cdH, A, clock;
  st := [0, 0, 0]; clock := Runtime();
  for id in [1..NrSmallGroups(n)] do
    if Runtime() - clock > cap then break; fi;
    G := SmallGroup(n, id);
    st[1] := st[1] + 1;
    cd := CDData(G);
    for H in cd.mem do
      if H = G then continue; fi;
      cdH := CDData(H);
      st[2] := st[2] + 1;
      Assert(0, cdH.m = Size(H) * Size(Centre(H)));
      for A in cdH.mem do
        st[3] := st[3] + 1;
        Assert(0, Size(A) * Size(Centralizer(G, A)) = cd.m);
      od;
    od;
  od;
  return st;
end;;

Print("order 16 [groups, proper members, inherited]: ", CheckInherit(16, 60000), "\n");
Print("order 32: ", CheckInherit(32, 120000), "\n");
Print("order 64 (capped prefix): ", CheckInherit(64, 240000), "\n");
QUIT;

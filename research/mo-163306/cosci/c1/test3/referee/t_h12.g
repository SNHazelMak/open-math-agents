# Referee test: H1.2 on amalgam-built Case-2 markings with M ~ N ~ Y, Y having an abelian maximal and |Y'| >= 16.
# H1.2 predicts: the three overgroups never have equal (degree multiset, element-order profile).
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c1/test3/referee/amalgam_h12.g");;
buf := [];; degEq := 0;; ordEq := 0;;
AmInvG := function(G)
  local v;
  v := [Collected(List(Irr(CharacterTable(G)), x -> x[1])), Collected(List(AsList(G), Order))];
  Add(buf, v);
  if Length(buf) = 3 then
    if buf[1][1] = buf[2][1] and buf[1][1] = buf[3][1] then degEq := degEq + 1; fi;
    if buf[1][2] = buf[2][2] and buf[1][2] = buf[3][2] then ordEq := ordEq + 1; fi;
    buf := [];
  fi;
  return v;
end;;
# control: weaker invariant (element orders only) to show the test is not vacuous
tot := rec(Y := 0, built := 0, tested := 0, invEq := 0);;
ctrl := 0;;
for n in [32, 64, 128] do
  for i in [1..NumberSmallGroups(n)] do
    Y := SmallGroup(n, i);
    if IsAbelian(Y) or Size(DerivedSubgroup(Y)) < 16 then continue; fi;
    if not ForAny(MaximalSubgroups(Y), IsAbelian) then continue; fi;
    tot.Y := tot.Y + 1;
    st := AmSearchY(Y, 40, 40);
    tot.built := tot.built + st.built; tot.tested := tot.tested + st.tested; tot.invEq := tot.invEq + st.invEq;
    Print("Y=", [n, i], " |Y'|=", Size(DerivedSubgroup(Y)), " pairs=", st.pairs, " thetas=", st.thetas, " phis=", st.phis, " built=", st.built, " invEq(deg+orders)=", st.invEq, " capped=", st.capped, "\n");
  od;
od;
Print("TOTAL ", tot, " degEqOnly=", degEq, " ordEqOnly=", ordEq, "\n");

# Referee test: H1.2 on amalgam-built markings with |Y| = 256 (|P| = 1024), Y with abelian maximal, |Y'| >= 16.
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
tot := rec(Y := 0, pairs := 0, built := 0, invEq := 0);;
n := 256;; start := Runtime();;
for i in [1..NumberSmallGroups(n)] do
  if Runtime() - start > 780000 then Print("TIME CUT at i=", i, "\n"); break; fi;
  Y := SmallGroup(n, i);
  ai := AbelianInvariants(Y);
  if Length(ai) < 2 or Maximum(ai) < 4 or Product(ai) > 16 then continue; fi;
  if not ForAny(MaximalSubgroups(Y), IsAbelian) then continue; fi;
  tot.Y := tot.Y + 1;
  st := AmSearchY(Y, 10, 10);
  tot.pairs := tot.pairs + st.pairs; tot.built := tot.built + st.built; tot.invEq := tot.invEq + st.invEq;
  Print("Y=", [n, i], " ab=", ai, " |Y'|=", Size(DerivedSubgroup(Y)), " pairs=", st.pairs, " built=", st.built, " invEq(deg+orders)=", st.invEq, " degEqSoFar=", degEq, " ordEqSoFar=", ordEq, "\n");
od;
Print("TOTAL ", tot, " degEqOnly=", degEq, " ordEqOnly=", ordEq, "\n");

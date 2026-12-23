Read("../screenlib.g");;
ScreenSelfTest();
Read("../g22/Lpg3_ids.g");;
# Check completeness, not just validity of the previous ID lists.
for b4 in LPG3_IDS do
  n4:=b4[1];
  if n4<=128 then
    ids4:=Filtered([1..NrSmallGroups(n4)],function(i)
      local P;
      P:=SmallGroup(n4,i);
      return not IsCyclic(P) and IsPGroup(AutomorphismGroup(P));
    end);
    Print(n4," noncyclic p-Aut count ",Length(ids4),", difference ",
        Difference(ids4,b4[2])," ",Difference(b4[2],ids4),"\n");
    if ids4<>b4[2] then ScreenFail("source list"); fi;
  fi;
od;
ScreenPass();

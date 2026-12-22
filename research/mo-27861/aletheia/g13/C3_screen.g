bad := "";
Fail := function(msg)
  if bad = "" then
    bad := msg;
  fi;
end;

if NrSmallGroups(729) <> 504 or NrSmallGroups(2187) <> 9310 then
  Fail("unexpected SmallGroups catalogue");
fi;

orders := [729, 2187];
expectedFamily := [56, 262];
expectedPGroup := [6, 43];
expectedOrders := [
  Concatenation(
    ListWithIdenticalEntries(2, 2187),
    ListWithIdenticalEntries(3, 6561),
    [19683]
  ),
  Concatenation(
    ListWithIdenticalEntries(5, 6561),
    ListWithIdenticalEntries(5, 19683),
    ListWithIdenticalEntries(28, 59049),
    ListWithIdenticalEntries(5, 177147)
  )
];

for j in [1..2] do
  n := orders[j];
  family := 0;
  pg := 0;
  actualOrders := [];
  for i in [1..NrSmallGroups(n)] do
    G := SmallGroup(n, i);
    if Length(AbelianInvariants(G)) = 2
       and NilpotencyClassOfGroup(G) >= 3
       and Size(Centre(G)) >= 9 then
      family := family + 1;
      A := AutomorphismGroup(G);
      if IsPGroup(A) then
        if PrimePGroup(A) <> 3 then
          Fail(Concatenation("wrong prime at ", String(n), ":", String(i)));
        fi;
        pg := pg + 1;
        Add(actualOrders, Size(A));
        if Size(A) <= n then
          Fail(Concatenation("non-growth at ", String(n), ":", String(i)));
        fi;
      fi;
    fi;
  od;
  if family <> expectedFamily[j] then
    Fail(Concatenation("family count at ", String(n)));
  fi;
  if pg <> expectedPGroup[j] then
    Fail(Concatenation("p-group-Aut count at ", String(n)));
  fi;
  if SortedList(actualOrders) <> SortedList(expectedOrders[j]) then
    Fail(Concatenation("automorphism-order profile at ", String(n)));
  fi;
od;

if bad = "" then
  Print("SCREEN PASS\n");
else
  Print("SCREEN FAIL ", bad, "\n");
fi;
QUIT;

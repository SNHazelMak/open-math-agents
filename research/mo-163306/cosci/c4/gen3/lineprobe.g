SizeScreen([4000,24]);
LoadPackage("smallgrp");
Om1 := function(G)
  return Subgroup(G, Filtered(Elements(G), x -> Order(x) <= 2));
end;
LineTest := function(n)
  local id, P, NS, N, W, Gs, ims, dims, bad, seen;
  bad := 0; seen := 0;
  for id in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, id);
    if IsAbelian(P) then continue; fi;
    NS := NormalSubgroups(P);
    for N in NS do
      if Index(P, N) <> 4 or not IsElementaryAbelian(P/N) then continue; fi;
      W := Om1(Centre(N));
      if Size(W) <= 2 then continue; fi;
      Gs := Filtered(NS, U -> Index(P, U) = 2 and IsSubset(U, N));
      if Length(Gs) <> 3 then continue; fi;
      ims := List(Gs, g -> CommutatorSubgroup(W, g));
      dims := List(Gs, g -> LogInt(Size(W)/Size(Centralizer(W, g)), 2));
      if not ForAll(dims, d -> d = 1) then continue; fi;
      seen := seen + 1;
      if not (Size(ims[1]) = 2 and ims[1] = ims[2] and ims[2] = ims[3]) then
        bad := bad + 1;
        if bad <= 5 then
          Print("BAD ", n, " ", id, " dims ", dims, " imsizes ", List(ims, Size), "\n");
        fi;
      fi;
    od;
  od;
  Print("ord ", n, " seen ", seen, " bad ", bad, "\n");
end;
LineTest(32);
LineTest(64);
LineTest(128);
QUIT;

# All noncyclic p-groups in the given orders whose automorphism group is a p-group.
# Record class, centre, and the same data for Aut.

Print("GAP ", GAPInfo.Version, "\n");

Report := function(p, n)
  local tot, i, G, A, s, cl, z, zinv, acl, az;
  tot := NrSmallGroups(p^n);
  Print("## order ", p^n, " library ", tot, "\n");
  for i in [1 .. tot] do
    G := SmallGroup(p^n, i);
    if IsCyclic(G) then continue; fi;
    A := AutomorphismGroup(G);
    if not IsPGroup(A) then continue; fi;
    s := Size(A);
    cl := NilpotencyClassOfGroup(G);
    z := Size(Centre(G));
    zinv := AbelianInvariants(Centre(G));
    acl := NilpotencyClassOfGroup(A);
    az := Size(Centre(A));
    Print("HIT ", p^n, " ", i, " class=", cl, " |Z|=", z, " Zinv=", zinv,
          " |Aut|=", s, " ratio=", s / (p^n), " classAut=", acl,
          " |ZAut|=", az, "\n");
  od;
end;

Report(3, 3);
Report(3, 4);
Report(3, 5);
Report(3, 6);
Report(5, 3);
Report(5, 4);
Report(7, 3);
Print("CHECK1_DONE\n");
QUIT;

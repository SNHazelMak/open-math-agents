SizeScreen([4000, 24]);;
TrySyl := function(n, md)
  local R, G, S, pc, phi, V, d;
  R := Integers mod md;
  G := GL(n, R);
  S := SylowSubgroup(G, 2);
  Print("GL(", n, ",Z/", md, ") Sylow |S| ", Size(S), "\n");
  if Size(S) > 65536 then
    Print("  too big\n");
    return;
  fi;
  pc := Image(IsomorphismPcGroup(S));
  Print("  ab ", AbelianInvariants(pc), " class ", NilpotencyClassOfGroup(pc),
        " exp ", Exponent(pc), " |P'| ", Size(DerivedSubgroup(pc)), "\n");
end;;
TrySyl(3, 8);
TrySyl(4, 4);
TrySyl(3, 16);
QUIT;

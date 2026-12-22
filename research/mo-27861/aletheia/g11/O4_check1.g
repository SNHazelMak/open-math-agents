# O4_check1.g -- stage-1 filter (no automorphism groups) for the computational
# corollary of O4.  Input O4_all.txt rows "n i s" = every non-cyclic group with
# Z(G) <> 1 of order n <= 511 whose automorphism group has order s > 511
# (from the census).  If G is a member of a 2-cycle {K, L} of O4 Thm A whose
# partner Aut(G) has order s, then (Thm A + |Out K||Out L| = |Z K||Z L|):
#   (P)  Z(G) <> 1 and the primes of |Z(G)|*|Out G| (|Out G| = s|Z|/n) number <= 2;
#   (H)  |Hom(G^ab, Z(G))| >= |Z(Aut G)| >= s/n, since Z(Aut G) <= Aut_c(G) embeds in
#        Hom(G, Z(G)) and |Out(Aut G)| = n |Z(Aut G)| / s >= 1.
# Usage: set INFILE, OUTFILE, PART, NPARTS, then Read this file.
HomOrd := function(a, b)
  local x, y, r;
  r := 1;
  for x in a do for y in b do r := r * Gcd(x, y); od; od;
  return r;
end;
rows := List(Filtered(SplitString(StringFile(INFILE), "\n"), x -> x <> ""),
             l -> List(SplitString(l, " "), Int));
PrintTo(OUTFILE, "");
cnt := [0, 0, 0];
k := 0;
for r in rows do
  k := k + 1;
  if k mod NPARTS = PART then
    cnt[1] := cnt[1] + 1;
    if cnt[1] mod 2000 = 0 then
      AppendTo(OUTFILE, "# progress ", cnt, " at ", r[1], " ", r[2], "\n");
    fi;
    G := SmallGroup(r[1], r[2]);
    z := Size(Centre(G));
    o := r[3] * z / r[1];
    if z > 1 and IsInt(o) and Length(Set(Factors(z * o))) <= 2 then
      cnt[2] := cnt[2] + 1;
      h := HomOrd(AbelianInvariants(G), AbelianInvariants(Centre(G)));
      if h * r[1] >= r[3] then
        cnt[3] := cnt[3] + 1;
        AppendTo(OUTFILE, r[1], " ", r[2], " ", r[3], " ", z, " ", h, "\n");
      fi;
    fi;
  fi;
od;
AppendTo(OUTFILE, "# part ", PART, " rows ", cnt[1], " P ", cnt[2], " PH ", cnt[3], " DONE\n");
QUIT;

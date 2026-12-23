SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");;

# Multiply one existing conjugate-by-t by g[7], hoping to cancel the square obstruction.
VComm := function(slot)
 local g, c, word, con, i, j, r, z, T, h, row, twist, extra;
 row := [1, 13, 6, 0, 0, 17, 24, 49, 5, 16, 0, 36];
 twist := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0];
 g := GeneratorsOfGroup(FreeGroup(14)); c := SingleCollector(g, 2);
 word := function(n, k, len)
   local v, i;
   v := One(g[1]);
   for i in [0..len-1] do
     if QuoInt(n, 2^i) mod 2 = 1 then v := v * g[k+i]; fi;
   od;
   return v;
 end;
 r := n -> word(n, 13, 2); z := n -> g[6]^QuoInt(n, 32) * word(n, 8, 5);
 T := n -> n mod 2 + 2 * (Sum([0..3], i -> (QuoInt(n, 2^(i+1)) mod 2) * (QuoInt(row[1], 2^i) mod 2)) mod 2);
 extra := function(i, h)
   if i = slot then return h * g[7]; else return h; fi;
 end;
 con := function(i, j, h)
   if not IsOne(h) then SetConjugate(c, i, j, g[i] * h); fi;
 end;
 SetPower(c, 1, g[7]);
 for i in [4, 5] do
   h := r(twist[i+8]);
   if not IsOne(h) then SetPower(c, i, h); fi;
 od;
 for i in [2, 3] do
   h := z(row[9+i]) * r(twist[i-1]);
   if not IsOne(h) then SetPower(c, i, h); fi;
 od;
 con(2, 1, extra(2, z(row[8]) * r(twist[3])));
 con(3, 1, extra(3, z(row[9]) * r(twist[4])));
 con(3, 2, z(row[10]) * r(twist[5]));
 for i in [4, 5] do
   con(i, 1, extra(i, z(row[i-2]) * r(twist[i+2])));
   for j in [2, 3] do
     con(i, j, z(row[2*j+i-4]) * r(twist[2*j+i]));
   od;
   con(6, i, r(i-2)); con(7, i, r(i-3));
 od;
 for j in [2, 3] do
   con(7, j, r(T(row[6+j])));
   con(2*j+5, j, g[13]); con(2*j+6, j, g[14]);
 od;
 for i in [8..12] do con(i, 1, extra(i, r(T(2^(i-8))))); od;
  if not IsConfluent(c) then return fail; fi;
 return GroupByRws(c);
end;;

for slot in [2, 3, 6, 8, 9, 10, 11, 12] do
  P := VComm(slot);
  if P = fail then
    Print("slot ", slot, " nonconfluent\n");
    continue;
  fi;
  Print("slot ", slot, " |P| ", Size(P));
  if Size(P) < 8192 then
    Print(" collapsed\n");
    continue;
  fi;
  g := Pcgs(P);
  M := Subgroup(P, g{Difference([1..Length(g)], [1, 7])});
  N := Subgroup(P, g{Difference([1..Length(g)], [4, 5])});
  Print(" |M| ", Size(M), " |N| ", Size(N),
        " OmM ", Size(Omega(M, 2, 1)), " OmN ", Size(Omega(N, 2, 1)),
        " expM ", Exponent(M), " expN ", Exponent(N),
        " abM ", AbelianInvariants(M), " abN ", AbelianInvariants(N), "\n");
od;
QUIT;

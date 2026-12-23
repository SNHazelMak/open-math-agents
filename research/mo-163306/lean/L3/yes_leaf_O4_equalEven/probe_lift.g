SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");;

# O4Plane with t^2 = g[7] of order 4 (t order 8), square of g[7] a central-ish relator word.
LiftPlane := function(row, twist, pow7)
 local g, c, word, con, i, j, r, z, T, h;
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
 con := function(i, j, h)
   if not IsOne(h) then SetConjugate(c, i, j, g[i] * h); fi;
 end;
 SetPower(c, 1, g[7]);
 if pow7 <> 0 then SetPower(c, 7, r(pow7)); fi;
 if Length(twist) = 13 then
   for i in [4, 5] do
     h := r(twist[i+8]);
     if not IsOne(h) then SetPower(c, i, h); fi;
   od;
 fi;
 for i in [2, 3] do
   h := z(row[9+i]) * r(twist[i-1]);
   if not IsOne(h) then SetPower(c, i, h); fi;
 od;
 con(2, 1, z(row[8]) * r(twist[3]));
 con(3, 1, z(row[9]) * r(twist[4]));
 con(3, 2, z(row[10]) * r(twist[5]));
 for i in [4, 5] do
   con(i, 1, z(row[i-2]) * r(twist[i+2]));
   for j in [2, 3] do
     con(i, j, z(row[2*j+i-4]) * r(twist[2*j+i]));
   od;
   con(6, i, r(i-2)); con(7, i, r(i-3));
 od;
 for j in [2, 3] do
   con(7, j, r(T(row[6+j])));
   con(2*j+5, j, g[13]); con(2*j+6, j, g[14]);
 od;
 for i in [8..12] do con(i, 1, r(T(2^(i-8)))); od;
 return GroupByRws(c);
end;;

row := [1, 13, 6, 0, 0, 17, 24, 49, 5, 16, 0, 36];;
tw := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0];;
Cheap := function(H)
  return [AbelianInvariants(H), Size(DerivedSubgroup(H)), Size(Centre(H)),
          NilpotencyClassOfGroup(H), Exponent(H), Size(Omega(H, 2, 1)),
          Size(Agemo(H, 2, 1)), RankPGroup(H)];
end;;
for p7 in [0, 1, 2, 3] do
  P := LiftPlane(row, tw, p7);
  g := Pcgs(P);
  Print("pow7 ", p7, " |P| ", Size(P), " ord t ", Order(g[1]), " ord v ", Order(g[7]),
        " d ", Length(AbelianInvariants(P)), " class ", NilpotencyClassOfGroup(P), "\n");
  if Size(P) <> 16384 and Size(P) <> 8192 then continue; fi;
  M := Subgroup(P, g{Difference([1..Length(g)], [1, 7])});
  N := Subgroup(P, g{Difference([1..Length(g)], [4, 5])});
  Print("  |M| ", Size(M), " |N| ", Size(N), " MN ", Size(ClosureGroup(M, N)) = Size(P), "\n");
  Print("  M ", Cheap(M), "\n  N ", Cheap(N), "\n");
od;
QUIT;

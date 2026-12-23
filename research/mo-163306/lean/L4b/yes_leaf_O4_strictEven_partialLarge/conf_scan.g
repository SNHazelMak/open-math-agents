SizeScreen([200, 8]);;
Base := function()
  local g, c;
  g := GeneratorsOfGroup(FreeGroup(13));
  c := SingleCollector(g, 2);
  SetPower(c, 1, g[5]);
  SetPower(c, 2, g[6]);
  SetPower(c, 3, g[4]);
  SetPower(c, 4, g[11]);
  SetConjugate(c, 3, 1, g[3] * g[7]);
  SetConjugate(c, 3, 2, g[3] * g[8]);
  SetConjugate(c, 4, 1, g[4] * g[9]);
  SetConjugate(c, 4, 2, g[4] * g[10]);
  SetConjugate(c, 7, 3, g[7] * g[9]);
  SetConjugate(c, 8, 3, g[8] * g[10]);
  return [g, c];
end;
for i in [5..13] do
  for j in [1, 2] do
    for z in [11, 12, 13] do
      bc := Base();
      g := bc[1];
      SetConjugate(bc[2], i, j, g[i] * g[z]);
      if IsConfluent(bc[2]) then
        Print("OK conj ", i, "^", j, " *= ", z, "\n");
      fi;
    od;
  od;
od;
# also commutators inside D
for i in [6..10] do
  for j in [5..i-1] do
    bc := Base();
    g := bc[1];
    SetConjugate(bc[2], i, j, g[i] * g[11]);
    if IsConfluent(bc[2]) then
      Print("OK Dcomm ", i, "^", j, "\n");
    fi;
  od;
od;
# t moving more of D
for i in [5, 6, 9, 10, 11] do
  bc := Base();
  g := bc[1];
  SetConjugate(bc[2], i, 3, g[i] * g[12]);
  if IsConfluent(bc[2]) then
    Print("OK t-move ", i, "\n");
  fi;
od;
Print("SCAN done\n");
QUIT;

SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");;

# O4Plane with extra central factors allowed in the three top commutators
# extra is a list of 3 booleans/0-1: multiply [d,t], [e,t], [e,d] conjugates by v=g7.
O4PlaneV := function(row, twist, extra)
  local g, c, word, con, i, j, r, z, T, h, w;
  g := GeneratorsOfGroup(FreeGroup(14)); c := SingleCollector(g, 2);
  word := function(n, k, len)
    local v, i;
    v := One(g[1]);
    for i in [0..len - 1] do
      if QuoInt(n, 2 ^ i) mod 2 = 1 then v := v * g[k + i]; fi;
    od;
    return v;
  end;
  r := n -> word(n, 13, 2);
  z := n -> g[6] ^ QuoInt(n, 32) * word(n, 8, 5);
  T := n -> n mod 2 + 2 * (Sum([0..3], i -> (QuoInt(n, 2 ^ (i + 1)) mod 2) * (QuoInt(row[1], 2 ^ i) mod 2)) mod 2);
  con := function(i, j, h)
    if not IsOne(h) then SetConjugate(c, i, j, g[i] * h); fi;
  end;
  SetPower(c, 1, g[7]);
  if Length(twist) = 13 then
    for i in [4, 5] do
      h := r(twist[i + 8]);
      if not IsOne(h) then SetPower(c, i, h); fi;
    od;
  fi;
  for i in [2, 3] do
    h := z(row[9 + i]) * r(twist[i - 1]);
    if not IsOne(h) then SetPower(c, i, h); fi;
  od;
  w := [z(row[8]) * r(twist[3]), z(row[9]) * r(twist[4]), z(row[10]) * r(twist[5])];
  if extra[1] = 1 then w[1] := w[1] * g[7]; fi;
  if extra[2] = 1 then w[2] := w[2] * g[7]; fi;
  if extra[3] = 1 then w[3] := w[3] * g[7]; fi;
  con(2, 1, w[1]);
  con(3, 1, w[2]);
  con(3, 2, w[3]);
  for i in [4, 5] do
    con(i, 1, z(row[i - 2]) * r(twist[i + 2]));
    for j in [2, 3] do
      con(i, j, z(row[2 * j + i - 4]) * r(twist[2 * j + i]));
    od;
    con(6, i, r(i - 2)); con(7, i, r(i - 3));
  od;
  for j in [2, 3] do
    con(7, j, r(T(row[6 + j])));
    con(2 * j + 5, j, g[13]); con(2 * j + 6, j, g[14]);
  od;
  for i in [8..12] do con(i, 1, r(T(2 ^ (i - 8)))); od;
  return GroupByRws(c);
end;

O4Cheap := function(G)
  local Z, D;
  Z := Centre(G); D := DerivedSubgroup(G);
  return [AbelianInvariants(G), AbelianInvariants(Z), List(LowerCentralSeries(G), Size),
          Exponent(G), Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)),
          AbelianInvariants(Centralizer(G, D)), Size(FrattiniSubgroup(G))];
end;

O4Try := function(extra)
  local P, g, M, N, a, b, outsM, outsN;
  P := O4PlaneV([1,13,6,0,0,17,24,49,5,16,0,36], [0,0,0,0,0,0,0,0,0,0,0,3,0], extra);
  if not IsInternallyConsistent(Pcgs(P)) then
    Print("extra ", extra, " INCONSISTENT\n");
    return;
  fi;
  g := Pcgs(P);
  M := Subgroup(P, g{Difference([1..14], [1, 7])});
  N := Subgroup(P, g{Difference([1..14], [4, 5])});
  a := O4Cheap(M); b := O4Cheap(N);
  outsM := Filtered([1..14], i -> g[i] in M and not g[i] in Omega(M, 2, 1));
  outsN := Filtered([1..14], i -> g[i] in N and not g[i] in Omega(N, 2, 1));
  Print("extra ", extra, " |P| ", Size(P), " class ", NilpotencyClassOfGroup(P),
        " Om ", a[5], " ", b[5], " outs ", outsM, outsN, "\n");
  Print("  MeqN ", a = b, " M ", a, "\n  N ", b, "\n");
end;

O4Try([0,0,0]);
O4Try([1,0,0]);
O4Try([0,1,0]);
O4Try([1,1,0]);
O4Try([1,0,1]);
O4Try([1,1,1]);
QUIT;

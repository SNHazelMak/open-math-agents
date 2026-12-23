SizeScreen([2000, 16]);;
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
P := GroupByRws(c);
pc := Pcgs(P);
Print("consistent ", IsInternallyConsistent(pc), " |P|=", Size(P), "\n");
D := Subgroup(P, pc{[5..13]});
M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
N := Subgroup(P, pc{[3..13]});
Print("|D| ", Size(D), " |M| ", Size(M), " |N| ", Size(N), " |MnN| ", Size(Intersection(M, N)), "\n");
Print("P/M ", AbelianInvariants(P/M), " P/N ", AbelianInvariants(P/N), "\n");
Inv := function(G)
  local Z, Der;
  Z := Centre(G); Der := DerivedSubgroup(G);
  return [Size(G), AbelianInvariants(G), AbelianInvariants(Z),
          List(LowerCentralSeries(G), Size), Exponent(G), RankPGroup(G),
          AbelianInvariants(Der), Size(Omega(G, 2, 1)), Size(Agemo(G, 2, 1)),
          NilpotencyClassOfGroup(G)];
end;
Print("M ", Inv(M), "\n");
Print("N ", Inv(N), "\n");
G1 := Subgroup(P, pc{Concatenation([1], [3..13])});
G2 := Subgroup(P, pc{Concatenation([2], [3..13])});
G3 := Subgroup(P, pc{Concatenation([1, 2], [3..13])});
Print("|G| ", List([G1, G2, G3], Size), "\n");
Print("G1 ", Inv(G1), "\n");
Print("G2 ", Inv(G2), "\n");
Print("G3 ", Inv(G3), "\n");
Print("MN ", Size(ClosureGroup(M, N)), "\n");
Print("DIAG done\n");
QUIT;

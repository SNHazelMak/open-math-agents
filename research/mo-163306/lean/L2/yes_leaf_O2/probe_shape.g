# Probe: O2 shape = (r,d)=(2,1) dual pairing, Case 2, C3-compatible.
# Builds a few pc groups and prints cheap invariants. Not an evaluator candidate.
SizeScreen([4000, 24]);
LoadPackage("polycyclic");

ProbeOne := function(name, rels, ords)
  local F, col, G, pc, i;
  F := FreeGroup(Length(ords));
  col := SingleCollector(F, ords);
  for i in rels do
    if i[1] = "pow" then
      SetPower(col, i[2], MappedWord(i[3], GeneratorsOfGroup(F), GeneratorsOfGroup(F)));
    elif i[1] = "com" then
      SetCommutator(col, i[2], i[3], MappedWord(i[4], GeneratorsOfGroup(F), GeneratorsOfGroup(F)));
    fi;
  od;
  G := PcpGroupByCollector(col);
  Print(name, " size=", Size(G), " class=", NilpotencyClassOfGroup(G),
        " d=", Length(AbelianInvariants(G)), " ab=", AbelianInvariants(G),
        " exp=", Exponent(G), " |P'|=", Size(DerivedSubgroup(G)), "\n");
  return G;
end;

# 12 generators: a=1,b=2,t=3 rel orders 2,2,4; D = g4..g12 rel order 2.
# t^2 = g4. Pairing generators w1=g5, w2=g6, z=g7.
# [w1,a]=1, [w1,b]=z, [w2,a]=z, [w2,b]=1, all with t trivial on W.
F := FreeGroup(12);
g := GeneratorsOfGroup(F);
# words
z := g[7]; w1 := g[5]; w2 := g[6]; t2 := g[4];
ords := [2,2,4,2,2,2,2,2,2,2,2,2];
rels := [
  ["pow", 3, t2],
  ["com", 5, 2, z],
  ["com", 6, 1, z]
];
ProbeOne("bare-pairing", rels, ords);

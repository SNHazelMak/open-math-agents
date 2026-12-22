# A nonsplit Q8-type extension of the symmetric four-generator class-two
# group N.  Coordinate and commutator permutations give a 3-cycle of G1,G2,G3.
Candidate := function()
  local g8F, g8f, g8x, g8u, g8v, g8w, g8a, g8b, g8rels, g8H, g8q;
  g8F := FreeGroup("x1", "x2", "x3", "x4", "u", "v", "w", "a", "b");
  g8f := GeneratorsOfGroup(g8F);
  g8x := g8f{[1..4]};
  g8u := g8f[5]; g8v := g8f[6]; g8w := g8f[7];
  g8a := g8f[8]; g8b := g8f[9];
  g8rels := Concatenation(
    List(g8x, z -> z^4),
    List([2..4], i -> g8x[i]^2 * g8x[1]^-2),
    [g8u^2, g8v^2, g8w^2],
    Flat(List([g8u, g8v, g8w], z -> List(g8x, x -> Comm(z, x)))),
    [Comm(g8v, g8u), Comm(g8w, g8u), Comm(g8w, g8v)],
    [Comm(g8x[2], g8x[1]) * g8u^-1,
     Comm(g8x[4], g8x[3]) * g8u^-1,
     Comm(g8x[3], g8x[1]) * g8v^-1,
     Comm(g8x[4], g8x[2]) * g8v^-1,
     Comm(g8x[4], g8x[1]) * g8w^-1,
     Comm(g8x[3], g8x[2]) * g8w^-1],
    [g8x[1]^g8a * (g8x[2] * g8u)^-1, g8x[2]^g8a * (g8x[1] * g8u)^-1,
     g8x[3]^g8a * (g8x[4] * g8u)^-1, g8x[4]^g8a * (g8x[3] * g8u)^-1,
     g8u^g8a * g8u^-1, g8v^g8a * g8v^-1, g8w^g8a * g8w^-1,
     g8x[1]^g8b * (g8x[3] * g8v)^-1, g8x[2]^g8b * (g8x[4] * g8v)^-1,
     g8x[3]^g8b * (g8x[1] * g8v)^-1, g8x[4]^g8b * (g8x[2] * g8v)^-1,
     g8u^g8b * g8u^-1, g8v^g8b * g8v^-1, g8w^g8b * g8w^-1],
    [g8a^2 * g8u^-1, g8b^2 * g8u^-1,
     Comm(g8b, g8a) * g8u^-1]);
  g8H := g8F / g8rels;
  g8q := EpimorphismPGroup(g8H, 2, 8);
  return Image(g8q);
end;

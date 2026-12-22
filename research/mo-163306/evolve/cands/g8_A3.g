# Symmetric class-two 2-group N of order 2048, with an A4-type pair of
# involutions on its four C4 generators.  The order-3 coordinate cycle
# permutes the three index-two extensions of N in P.
Candidate := function()
  local g8F, g8f, g8x, g8u, g8v, g8w, g8rels, g8H, g8q, g8N, g8n,
        g8a, g8b, g8A, g8C, g8alpha;
  g8F := FreeGroup("x1", "x2", "x3", "x4", "u", "v", "w");
  g8f := GeneratorsOfGroup(g8F);
  g8x := g8f{[1..4]};
  g8u := g8f[5]; g8v := g8f[6]; g8w := g8f[7];
  g8rels := Concatenation(
    List(g8x, a -> a^4),
    [g8u^2, g8v^2, g8w^2],
    Flat(List([g8u, g8v, g8w], z -> List(g8x, a -> Comm(z, a)))),
    [Comm(g8v, g8u), Comm(g8w, g8u), Comm(g8w, g8v)],
    [Comm(g8x[2], g8x[1]) * g8u^-1,
     Comm(g8x[4], g8x[3]) * g8u^-1,
     Comm(g8x[3], g8x[1]) * g8v^-1,
     Comm(g8x[4], g8x[2]) * g8v^-1,
     Comm(g8x[4], g8x[1]) * g8w^-1,
     Comm(g8x[3], g8x[2]) * g8w^-1]);
  g8H := g8F / g8rels;
  g8q := EpimorphismPGroup(g8H, 2, 2);
  g8N := Image(g8q);
  g8n := List(GeneratorsOfGroup(g8H), h -> Image(g8q, h));
  g8a := GroupHomomorphismByImages(g8N, g8N, g8n,
    [g8n[2], g8n[1], g8n[4], g8n[3], g8n[5], g8n[6], g8n[7]]);
  g8b := GroupHomomorphismByImages(g8N, g8N, g8n,
    [g8n[3], g8n[4], g8n[1], g8n[2], g8n[5], g8n[6], g8n[7]]);
  g8A := Group(g8a, g8b);
  g8C := Group((1,2)(3,4), (1,3)(2,4));
  g8alpha := GroupHomomorphismByImages(g8C, g8A,
    GeneratorsOfGroup(g8C), [g8a, g8b]);
  return Image(IsomorphismPcGroup(SemidirectProduct(g8C, g8alpha, g8N)));
end;

# sigma-symmetric 2-quotient: sigma: a->b, b->(ab)^-1 (order 3); relators closed under sigma; class-4 2-quotient of order 1024
Candidate := function()
  local g5F, g5a, g5b, g5sig, g5r, g5t, g5s, g5Q, g5P;
  g5F := FreeGroup("a", "b");
  g5a := g5F.1;
  g5b := g5F.2;
  g5sig := GroupHomomorphismByImages(g5F, g5F, [g5b, (g5a*g5b)^-1]);
  g5r := [g5a^4, g5b^4, (g5a*g5b)^4, Comm(g5a, g5b)^4];
  g5t := g5r;
  g5s := [];
  for g5P in [1..3] do
    g5t := List(g5t, x -> Image(g5sig, x));
    Append(g5s, g5t);
  od;
  g5Q := g5F / g5s;
  g5P := Range(EpimorphismPGroup(g5Q, 2, 4));
  return g5P;
end;




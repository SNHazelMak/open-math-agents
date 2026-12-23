SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");;
P := O4Plane([1,13,6,0,0,17,24,49,5,16,0,36], [0,0,0,0,0,0,0,0,0,0,0,3,0]);;
g := Pcgs(P);;
mk := O4Mark(P);; M := mk[2];; N := mk[3];;
invM := Filtered(AsList(M), x -> Order(x) <= 2);;
Print("invM ", Length(invM), "\n");
# find a pair of involutions multiplying to x = g[4]
x := g[4];
found := 0;
for a in invM do
  b := a * x;
  if Order(b) <= 2 then
    found := found + 1;
    if found <= 3 then Print("x=a*b orders ", Order(a), Order(b), " a in N ", a in N, "\n"); fi;
  fi;
od;
Print("pairs for x ", found, "\n");
# squares of t*generator
Print("squares t*gi: ", List([1..14], i -> [i, Order(g[1] * g[i]), ExponentsOfPcElement(Pcgs(P), (g[1] * g[i]) ^ 2)]), "\n");
QUIT;

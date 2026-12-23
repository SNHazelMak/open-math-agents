SizeScreen([4000, 24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L2/yes_leaf_O4/strict.g");;
P := O4Plane([1,13,6,0,0,17,24,49,5,16,0,36], [0,0,0,0,0,0,0,0,0,0,0,3,0]);;
g := Pcgs(P);;
mk := O4Mark(P);;
M := mk[2]; N := mk[3];;
Print("gens in Phi? ", List(g, x -> x in FrattiniSubgroup(P)), "\n");
Print("M gens outside Om ", Filtered([1..14], i -> g[i] in M and not g[i] in Omega(M, 2, 1)), "\n");
Print("N gens outside Om ", Filtered([1..14], i -> g[i] in N and not g[i] in Omega(N, 2, 1)), "\n");
Print("orders ", List(g, Order), "\n");
Print("squares ", List(g, x -> Position(AsList(P), x^2)), "\n");
# which central involutions lie in Omega(M) but the quotient rank
Print("|Z| ", Size(Centre(P)), " Z in M ", IsSubset(M, Centre(P)), " Z in N ", IsSubset(N, Centre(P)), "\n");
Print("OmM / OmN cap ", Size(Intersection(Omega(M,2,1), Omega(N,2,1))), "\n");
QUIT;

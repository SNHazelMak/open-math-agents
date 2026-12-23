Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
G := SmallGroup(128, 1000);;
t := Runtime();;
AG := AutomorphismGroup(G);;
Print("aut ", Runtime()-t, " |Aut|=", Size(AG), " |ZAut|=", Size(Center(AG)), "\n");
t := Runtime();;
A := AutSucc(G);;
Print("autsucc-after-cache ", Runtime()-t, " |A|=", Size(A), "\n");
ZA := Center(AG);;
alpha := Random(ZA);;
t := Runtime();;
n := 0;;
for g in G do
  d := g^-1 * Image(alpha, g);
  n := n + 1;
od;
Print("full scan one alpha |G|=128 time ", Runtime()-t, " n=", n, "\n");
# harder id near the end
G := SmallGroup(128, 2328);;
t := Runtime();;
AG := AutomorphismGroup(G);;
Print("aut-last ", Runtime()-t, " |Aut|=", Size(AG), " |ZA|=", Size(Center(AG)), "\n");
G := SmallGroup(729, 400);;
t := Runtime();;
AG := AutomorphismGroup(G);;
Print("aut-729 ", Runtime()-t, " |Aut|=", Size(AG), " |ZA|=", Size(Center(AG)), " elab ", IsElementaryAbelian(Center(G)), "\n");
QUIT_GAP(0);

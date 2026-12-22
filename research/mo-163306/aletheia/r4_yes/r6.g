SizeScreen([4000,24]);;
CAPAFTERHOMS := true;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r4_yes/sym_body.g");
for h in [32,33,49,50] do H := SmallGroup(48,h); RunFamily(H, Concatenation("48_",String(h)), 64, [3..267], 10^5, 4); od;
Print("FINISHED stats=", [STATS.P, STATS.N, STATS.NB, STATS.M, STATS.key], " hits=", Length(STATS.hits), "\n");
QUIT;

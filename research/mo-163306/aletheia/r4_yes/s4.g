SizeScreen([4000,24]);;
CAPAFTERHOMS := true;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r4_yes/sym_body2.g");
for h in [33,49,50] do H := SmallGroup(48,h); RunFamily(H, Concatenation("48_",String(h)), 64, [3..267], 10^5, 6); od;
Print("FINISHED stats=", [STATS.P, STATS.N, STATS.NB, STATS.M, STATS.Mmov, STATS.d, STATS.ab, STATS.abmov, STATS.sep, STATS.key], " hits=", Length(STATS.hits), "\n");
QUIT;

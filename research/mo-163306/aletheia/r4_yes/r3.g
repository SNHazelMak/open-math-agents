SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r4_yes/sym_body.g");
for h in [3,68,69,70,71,72,73,74,196,197,198,199,200,201,202,203,204,228,229] do H := SmallGroup(96,h); RunFamily(H, Concatenation("96_",String(h)), 32, [2..51], 10^6, 6); od;
Print("FINISHED stats=", [STATS.P, STATS.N, STATS.NB, STATS.M, STATS.key], " hits=", Length(STATS.hits), "\n");
QUIT;

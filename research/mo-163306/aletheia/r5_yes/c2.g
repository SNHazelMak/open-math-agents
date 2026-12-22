SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r5_yes/census.g");;
DL := Runtime() + 500000;;
for h in [31,32,33] do R5Family(SmallGroup(48,h), Concatenation("48_",String(h)), 64, [1..267], 10^6, 15, DL); od;
Print("FINISHED ", R5Stats(), "\n");
QUIT;

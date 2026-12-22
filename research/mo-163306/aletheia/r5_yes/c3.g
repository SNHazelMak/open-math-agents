SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r5_yes/census.g");;
DL := Runtime() + 500000;;
for h in [3,13] do R5Family(SmallGroup(24,h), Concatenation("24_",String(h)), 128, [1..400], 10^6, 15, DL); od;
Print("FINISHED ", R5Stats(), "\n");
QUIT;

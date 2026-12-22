SizeScreen([4000,24]);;
CAPAFTERHOMS := true;;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r4_yes/sym_body.g");
for h in [3, 4, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1496, 1497, 1498, 1499, 1500, 1501, 1502, 1503, 1504, 1505, 1506, 1507, 1508, 1509, 1539, 1540, 1541] do H := SmallGroup(192,h); RunFamily(H, Concatenation("192_",String(h)), 16, [2..14], 10^5, 4); od;
Print("FINISHED stats=", [STATS.P, STATS.N, STATS.NB, STATS.M, STATS.key], " hits=", Length(STATS.hits), "\n");
QUIT;

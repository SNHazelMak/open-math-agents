Print("nargs ", NumberArgumentsFunction(PcGroupCode), "\n");
code := 280036461045283096929681282389419002905689673876001550157532136513988447539736107109530653507692634116;
P := PcGroupCode(code, 8192);
Print("size ", Size(P), " d ", RankPGroup(P), " cl ", NilpotencyClassOfGroup(P), " ab ", AbelianInvariants(P), "\n");
QUIT;

SizeScreen([4000,24]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g9_A1.g");
PP:=Candidate();
DD:=DerivedSubgroup(PP);
Print("g9_A1 |P|=",Size(PP)," P' inv ",AbelianInvariants(DD)," |P2|=",Size(Agemo(DD,2,1))," cyclic ",IsCyclic(Agemo(DD,2,1)),"\n");
QUIT;

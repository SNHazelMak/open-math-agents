Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
# known-false claim (round 14 C4 original): Aut^2(P_4) = P_4
P:=SmallGroup(64,31);; B:=AutSucc(AutSucc(P));;
if Size(B)=Size(P) and IsomorphismGroups(B,P)<>fail then ScreenPass(); else ScreenFail("Aut^2(P4) not P4"); fi;

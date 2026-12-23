Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
Probe:=function(n,ids,p)
 local i,P,A;
 for i in ids do P:=SmallGroup(n,i); A:=AutSucc(P); Print([n,i]," P=",Size(P)," A=",Size(A)," ratio=",Size(A)/Size(P)," p",p,"\n"); od;
end;
Probe(16,[4],2); Probe(32,[9,10,13,14,29],2); Probe(64,[10,11,12,38,63,166],2); Probe(81,[4],3); Probe(243,[3,41,42],3);
QUIT;

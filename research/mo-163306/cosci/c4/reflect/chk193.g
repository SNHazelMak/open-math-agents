Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/reflect/lib.g");;
P:=SmallGroup(64,193);; Ms:=EvKernelsToC4(P);; tr:=EvTriples(P);; done:=false;;
for r in tr[2] do N:=r[1]; G:=tr[1]{r[2]}; for M in Ms do if not done and Size(ClosureGroup(M,N))=64 and not IsAbelian(N) then
 D:=Intersection(M,N); done:=true;
 Print("P/M ",IdGroup(P/M)," P/N ",IdGroup(P/N)," |D| ",Size(D)," M ",IdGroup(M)," N ",IdGroup(N)," G ",List(G,IdGroup)," d ",[RankPGroup(M),RankPGroup(N)],List(G,RankPGroup),"\n");
 Print(" inv M,N ",[Number(M,x->Order(x)=2),Number(N,x->Order(x)=2)]," inv G ",List(G,g->Number(g,x->Order(x)=2)),"\n");
 fi; od; od;
QUIT;

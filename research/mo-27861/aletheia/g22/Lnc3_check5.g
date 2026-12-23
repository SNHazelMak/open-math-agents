Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnc3_common.g");

cases:=0;
for qid in [[16,7],[16,8],[16,9]] do
  Q:=SmallGroup(qid[1],qid[2]);
  N:=SmallGroup(8,3);
  A:=AutomorphismGroup(N);
  IA:=IsomorphismGroups(N,A);
  quot:=GQuotients(Q,N);
  Print("BASE ",qid," quotientsToD8=",Length(quot),"\n");
  for h in quot do
    act:=CompositionMapping(IA,h);
    P0:=SemidirectProduct(Q,act,N);
    iso:=IsomorphismPcGroup(P0);
    P:=Image(iso); K:=Image(Embedding(P0,2)*iso);
    S:=Image(Embedding(P0,1)*iso);
    moversCount:=Lnc3PrimeMoverCount(P,K,S);
    R:=Lnc3Rel(AutomorphismGroup(P),P,K);
    cases:=cases+1;
    Print("CASE ",cases," Q=",qid," P=",SafeId(P)," |P|=",Size(P),
      " moversQPrime=",moversCount," |R|=",Size(R),
      " gain=",LogInt(Size(R),2)-3," Rpgroup=",IsPGroup(R),"\n");
    if moversCount=0 then Error("action unexpectedly kills Q prime"); fi;
  od;
od;
if cases=0 then Error("no class-three quotient actions"); fi;
Print("LNC3 CHECK5 PASS cases=",cases,"\n");
QUIT_GAP(0);

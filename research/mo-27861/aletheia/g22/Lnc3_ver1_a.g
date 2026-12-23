Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnc3_ver1_common.g");
# Claim 2: all surjections Q -> Aut(D8) up to Aut(D8)-conjugacy, not just one choice
N:=SmallGroup(8,3); A:=AutomorphismGroup(N);
for qid in [7,8,9] do
  Q:=SmallGroup(16,qid);
  homs:=Filtered(AllHomomorphismClasses(Q,A),h->Size(Image(h))=8);
  Print("Q=",qid," surjection classes ",Length(homs),"\n");
  for h in homs do
    P0:=SemidirectProduct(Q,h,N); iso:=IsomorphismPcGroup(P0); P:=Image(iso);
    K:=Image(Embedding(P0,2)*iso);
    dmove:=Size(Image(h,DerivedSubgroup(Q)));
    r1:=VRel(P,K); r2:=VRelPerm(P,K);
    Print("  id=",IdGroup(P)," |Q'image|=",dmove," R(subgroupProperty)=",r1," R(permAut brute)=",r2,"\n");
  od;
od;
Print("VER A DONE\n");
QUIT_GAP(0);

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/P5_ver1_data.g");;
# Aut orders of the six sharp cases via a permutation representation (non-autpgrp path)
for r in Filtered(V1Data,x->x[5]=1024) do
  n:=[512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,1024,512,512][r[1]];
  P:=PcGroupCode(r[4],n); Q:=Image(IsomorphismPermGroup(P));
  Q:=Image(SmallerDegreePermutationRepresentation(Q));
  a:=Size(AutomorphismGroup(Q));
  Print("PERM ",r{[1,2]}," ",a," ",a=r[5],"\n");
od;
Print("PERMDONE\n");
QUIT;

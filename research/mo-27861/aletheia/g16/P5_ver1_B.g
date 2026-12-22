Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g16/P5_ver1_data.g");;
VPairs := [
  [16,3,[8,4]], [16,3,[16,2]], [16,3,[32]],
  [32,2,[8,2]], [32,6,[16]], [32,9,[8,2]], [32,9,[16]], [32,24,[16]],
  [64,8,[8]], [64,18,[8]], [64,32,[8]], [64,34,[8]], [64,35,[8]],
  [64,67,[8]], [64,90,[8]], [64,91,[8]], [64,99,[8]], [64,123,[8]],
  [128,2,[4,2]], [128,65,[4]], [128,75,[4]] ];;
for key in VKeys do
  r:=First(V1Data,x->x{[1,2]}=key); pp:=VPairs[r[1]];
  P:=PcGroupCode(r[4],pp[1]*Product(pp[3])); e:=Exponent(Centre(P));
  A:=AutSucc(P); ea:=Exponent(Centre(A));
  B:=Image(IsomorphismPcGroup(AutomorphismGroup(A))); eb:=Exponent(Centre(B));
  Print("W ",key," ",Size(A)," ",e," ",ea," ",Size(B)," ",IsPGroup(B)," ",eb," ",eb<e,"\n");
od;
Print("V3DONE\n");
QUIT;

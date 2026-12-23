Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();;
Pm := function(m)
  local F,a,b,t,q,G;
  q:=2^(m-2);
  F:=FreeGroup("a","b","t");; a:=F.1; b:=F.2; t:=F.3;
  G:=F/[a^(4*q),b^2,t^2,Comm(a,b),t^-1*a*t*(a^(q+1)*b)^-1,t^-1*b*t*(a^(2*q)*b)^-1];
  return Image(IsomorphismPcGroup(G));
end;;
for m in [4,7,8] do
  P:=Pm(m); A:=AutSucc(P); A2:=AutSucc(A);
  # re-present with a different pcgs to vary the AUTPGRP input
  H:=PcGroupWithPcgs(SpecialPcgs(A2));
  A3:=AutomorphismGroup(H);
  Print("T3 m=",m," orders=",[Size(P),Size(A),Size(A2),Size(A3)]," factors3=",Collected(Factors(Size(A3))),"\n");
od;
QUIT_GAP(0);;

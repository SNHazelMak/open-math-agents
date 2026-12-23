Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();
SizeScreen([200,50]);;
# independent model: pc group from fp presentation via 2-quotient
ModelM := function(Ez,m)
  local F,x,y,Q,G;
  F:=FreeGroup("x","y"); x:=F.1; y:=F.2;
  Q:=F/[x^(m*Ez), y^m, y^-1*x*y*x^-(1+Ez)];
  G:=Image(EpimorphismPGroup(Q,2,30));
  if Size(G)<>m^2*Ez then Error("model size ",Ez," ",m," ",Size(G)); fi;
  return G;
end;;

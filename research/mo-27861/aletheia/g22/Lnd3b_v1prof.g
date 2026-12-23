Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/Lnd3b_v1lib.g");;
for i in [1..14] do
 P:=SmallGroup(16,i);
 for N in NormalSubgroups(P) do
  if IsTrivial(N) or Size(N)=Size(P) then continue; fi;
  pi := NaturalHomomorphismByNormalSubgroup(P,N); pi := pi*IsomorphismPcGroup(Image(pi));
  t:=Runtime(); m:=VMp(P,pi,2); t1:=Runtime()-t;
  t:=Runtime(); rho:=VSucc(P,pi); t2:=Runtime()-t;
  t:=Runtime(); K:=Kernel(rho); t3:=Runtime()-t;
  Print([i,Size(N),Size(K),t1,t2,t3],"\n");
 od;
od;
QUIT_GAP(0);

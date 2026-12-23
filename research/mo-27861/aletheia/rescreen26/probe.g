Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
Probe:=function(id)
 local P,t,N,A,ap;
 P:=SmallGroup(128,id); t:=Runtime(); N:=NormalSubgroups(P); Print(id," normals ",Runtime()-t," ms count ",Length(N),"\n");
 t:=Runtime(); A:=AutSucc(P); Print(id," aut ",Runtime()-t," ms size ",Size(A)," p=",IsPGroup(A),"\n");
end;
for id in [1000,1100,1200,1500,2000,2200] do Probe(id); od;
QUIT;

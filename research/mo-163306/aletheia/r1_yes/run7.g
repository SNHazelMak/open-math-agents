F4Dir := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r1_yes";;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r1_yes/fam4.g");;
cnt:=0;; for id in [1..267] do P0:=SmallGroup(64,id); for c in F4Cases(P0) do if IdGroup(c[1])=IdGroup(c[2]) then cnt:=cnt+1; if cnt<=6 then b:=F4Build(P0,c[1],c[2]); Print(id, " N0=", IdGroup(c[1]), " P0/N0gens ", Size(b[1]), " Nab=", AbelianInvariants(b[2]), " Kab=", List(F3Kernels(b[1]), M->AbelianInvariants(M)), "\n"); fi; fi; od; od;
Print(cnt,"\n");
QUIT;

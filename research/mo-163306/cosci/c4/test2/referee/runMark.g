Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/test2/mark.g");;
st:=Runtime();;
for n in [32,64] do for i in [1..NumberSmallGroups(n)] do ScreenMark(SmallGroup(n,i),n,i); od; od;
Print("done 64 cpu ",Runtime()-st,"\n");
for i in [1..NumberSmallGroups(128)] do
  if Runtime()-st>600000 then Print("CAP 128 at ",i,"\n"); break; fi;
  ScreenMark(SmallGroup(128,i),128,i); od;
Print("done 128 cpu ",Runtime()-st," ",St,"\n");
Summ();
PrintTo("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c4/test2/referee/mark_pat.txt",Pat);
QUIT;


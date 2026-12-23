Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
Print("rankglobal=", IsBoundGlobal("RankPGroup"),
      " maxabel=", IsBoundGlobal("MaximalAbelianSubgroups"), "\n");
for P in [SmallGroup(8,3), SmallGroup(8,4), SmallGroup(16,14)] do
  Print(IdGroup(P), " RankPGroup=");
  if IsBoundGlobal("RankPGroup") then
    Print(ValueGlobal("RankPGroup")(P));
  fi;
  if IsBoundGlobal("MaximalAbelianSubgroups") then
    Print(" maxabel=", Length(ValueGlobal("MaximalAbelianSubgroups")(P)));
  fi;
  Print("\n");
od;
QUIT_GAP(0);

# Use the repeated order-256 overgroup of the rank-five control as a fresh kernel type.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");

Candidate := function()
  if IsBound(AmFirst) then Unbind(AmFirst); fi;
  AmSearchY(SmallGroup(256,14172),1,1);
  if not IsBound(AmFirst) then Error("expected marked amalgam was not built"); fi;
  return AmFirst.P;
end;

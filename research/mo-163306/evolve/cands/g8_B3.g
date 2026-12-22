# Case-2 amalgam of two copies of Y; the marked quotient identifies a C4-kernel
# in one copy with a C2^2-kernel in the other, forcing the desired M ~= N.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");

Candidate := function()
  if IsBound(AmFirst) then Unbind(AmFirst); fi;
  AmSearchY(SmallGroup(256,320),1,1);
  if not IsBound(AmFirst) then Error("expected marked amalgam was not built"); fi;
  return AmFirst.P;
end;

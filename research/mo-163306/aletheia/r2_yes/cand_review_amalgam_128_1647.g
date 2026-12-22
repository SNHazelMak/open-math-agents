# Reproduces the first marked amalgam in the verifier's later-seed sample.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");
Candidate := function()
  Unbind(AmFirst);
  AmSearchY(SmallGroup(128,1647),2,2);
  if not IsBound(AmFirst) then Error("expected marked amalgam not constructed"); fi;
  return AmFirst.P;
end;

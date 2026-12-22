# Case-2 configuration of order 512 produced by the amalgam construction (Lemma 1 of draft_1.md) from
# Y = SmallGroup(128,129): the first (Da, Db, theta, phi) found by AmSearchY. M ~ N ~ Y by construction.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r2_yes/amalgam.g");
Candidate := function()
  local st;
  Unbind(AmFirst);
  st := AmSearchY(SmallGroup(128, 129), 1, 1);
  return AmFirst.P;
end;

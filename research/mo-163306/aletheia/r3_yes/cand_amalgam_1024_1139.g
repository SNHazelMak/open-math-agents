# Order-1024 amalgam near-miss over Y = SmallGroup(256,1139) (|Y'| = 4, involution triple (16,16,16) observed).
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r3_yes/amalgam3.g");

Candidate := function()
  if IsBound(AmFirst) then Unbind(AmFirst); fi;
  AmT0 := NanosecondsSinceEpoch(); AmTmax := 120*10^9;
  AmSearchY(SmallGroup(256,1139),1,1);
  if not IsBound(AmFirst) then Error("expected marked amalgam was not built"); fi;
  return AmFirst.P;
end;

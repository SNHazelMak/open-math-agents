# Case-2 amalgam of two copies of Y; the gluing identifies a C4-kernel in one
# copy with an isomorphic C2^2-kernel in the other, forcing M ~= N.  The base
# Y=SG(256,13409) was chosen because the resulting three overgroups retain
# equal abelianisations and derived-subgroup data and differ only later.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r3_yes/amalgam3.g");

Candidate := function()
  if IsBound(AmFirst) then Unbind(AmFirst); fi;
  AmT0 := NanosecondsSinceEpoch(); AmTmax := 120*10^9;
  AmSearchY(SmallGroup(256,13409),1,1);
  if not IsBound(AmFirst) then Error("selected amalgam was not built"); fi;
  return AmFirst.P;
end;

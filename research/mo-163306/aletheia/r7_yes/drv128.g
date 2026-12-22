LoadPackage("io");;
FAMIDS := [];;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r7_yes/moved128b.g");
RunTO := function(ids)
  local id, r;
  for id in ids do
    r := IO_CallWithTimeout(rec(seconds := 40), function() FAMIDS := [id]; Run(); return true; end);
    if r[1] = false then Print("TIMEOUT ", id, "\n"); fi;
  od;
end;;



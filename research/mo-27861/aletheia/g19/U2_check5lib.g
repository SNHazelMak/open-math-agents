# U2 check 5: as U2_driver_progress.g but |P| = 64, covers enumerated with GQuotients (nonabelian P only;
# an abelian P has no nonabelian quotient). One cover per kernel.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g19/U2_driver_progress.g");
U2Covers := function(Q, n)
  local res, i, P, ks, e, K;
  res := [];
  for i in [1..NumberSmallGroups(n)] do
    P := SmallGroup(n, i);
    if not IsAbelian(P) then
      ks := [];
      for e in GQuotients(P, Q) do
        K := Kernel(e);
        if not ForAny(ks, x -> x = K) then Add(ks, K); Add(res, [i, P, K, e]); fi;
      od;
    fi;
  od;
  Print("covers enumerated: ", Length(res), "\n");
  return res;
end;


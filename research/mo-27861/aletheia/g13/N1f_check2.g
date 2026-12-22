# N1f check 2: shear lemma on all covers P -> P/N with P a p-group, P/N nonabelian.
# Usage: set N1F_ORDERS before reading, or defaults below.
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g13/N1f_lib.g");
if not IsBound(N1F_ORDERS) then N1F_ORDERS := [16, 32, 81]; fi;
Print("GAP ", GAPInfo.Version, " orders ", N1F_ORDERS, "\n");
RunCheck2 := function(orders)
  local n, i, P, A, N, rr, tot, nbad, minratio, minex, eqRS, noncentral, hist, key, t0;
  for n in orders do
    t0 := Runtime();
    tot := 0; nbad := 0; minratio := infinity; minex := fail; eqRS := 0; noncentral := 0; hist := rec();
    for i in [1 .. NrSmallGroups(n)] do
      P := SmallGroup(n, i);
      if IsAbelian(P) then continue; fi;
      A := fail;
      for N in NormalSubgroups(P) do
        if Size(N) = 1 or Size(N) = n then continue; fi;
        if IsAbelian(P / N) then continue; fi;
        if A = fail then A := AutomorphismGroup(P); fi;
        rr := N1fCover(P, N, A);
        tot := tot + 1;
        if Length(rr.bad) > 0 then nbad := nbad + 1; Print("BAD ", [n, i], " |N|=", Size(N), " ", rr.bad, "\n"); continue; fi;
        if not rr.central then
          noncentral := noncentral + 1;
          if rr.nR / rr.nN < minratio then minratio := rr.nR / rr.nN; minex := [[n, i], rr]; fi;
          if rr.nR = rr.nS then eqRS := eqRS + 1; fi;
          key := Concatenation("RoverS_", String(rr.nR / rr.nS));
          if not IsBound(hist.(key)) then hist.(key) := 0; fi;
          hist.(key) := hist.(key) + 1;
        fi;
      od;
    od;
    Print("order ", n, ": covers with nonabelian Q ", tot, ", violations ", nbad,
          ", noncentral N ", noncentral, ", of which R=S ", eqRS, "\n");
    Print("  min |R|/|N| over noncentral N: ", minratio, " at ", minex, "\n");
    Print("  histogram |R:S| over noncentral N: ", List(RecNames(hist), x -> [x, hist.(x)]), "\n");
    Print("  time ", Runtime() - t0, " ms\n");
  od;
end;
RunCheck2(N1F_ORDERS);
Print("DONE\n");
QUIT;

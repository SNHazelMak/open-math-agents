Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/Loc_ver1_lib.g");;
for q in [27,81,243,729,3125] do
  nodd := 0; nbad := 0; nsmallK := 0; nsmallKinv := 0;
  for i in [1..NrSmallGroups(q)] do
    T := SmallGroup(q, i);
    p := PrimePGroup(T);
    if not IsAbelian(T) then
      s := AutomorphismGroupPGroup(T).size;
      if s mod 2 = 1 or true then
        r := VWKernel(T);
        ok := HasEARank(r[2], p, 3);
        if s mod 2 = 1 then
          nodd := nodd + 1;
          Print("odd Aut: ", [q,i], " |Aut|=", s, " |K|=", Size(r[2]), " K>=C_p^3: ", ok, " rank(Aut)>=3: ", HasEARank(r[1],p,3), "\n");
          if not ok then nbad := nbad + 1; Print("COUNTEREXAMPLE ", [q,i], "\n"); fi;
        elif not ok then
          nsmallK := nsmallK + 1;
        fi;
      fi;
    fi;
  od;
  Print("order ", q, " oddAut=", nodd, " bad=", nbad, " evenAut-with-small-K=", nsmallK, "\n");
od;
Print("VER END\n");
QUIT_GAP(0);


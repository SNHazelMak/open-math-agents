Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();
# branch statistics for odd-|Aut| inputs: dims of V and W; whether the inner branch suffices
tally := rec(shifts:=0, inner:=0, needShear:=0);
for q in [729, 3125, 16807, 2187] do
  for i in [1..NrSmallGroups(q)] do
    T := SmallGroup(q,i); p := PrimePGroup(T);
    if not IsAbelian(T) and AutomorphismGroupPGroup(T).size mod 2 = 1 then
      dV := Length(MinimalGeneratingSet(T));
      dW := Length(Filtered(AbelianInvariants(Centre(T)), x -> true));
      if dV*dW >= 3 then tally.shifts := tally.shifts + 1;
      else
        Q := T/Centre(T);
        if ForAny(Elements(Q), t -> IsOne(t^p) and not t in Centre(Q)) then tally.inner := tally.inner + 1;
        else tally.needShear := tally.needShear + 1; Print("shear case ", [q,i], "\n"); fi;
        Print("low-dim odd case ", [q,i], " dV=", dV, " dW=", dW, "\n");
      fi;
    fi;
  od;
  Print(q, " ", tally, "\n");
od;
Print("VER E END\n");
QUIT_GAP(0);

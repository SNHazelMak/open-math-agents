# C1v_rev_zaut.g : max-centre-prime lemma. For every K of order <= 200 (orders 128, 192 skipped) with Z(K) <> 1,
# check that every prime dividing |Z(Aut K)| is <= the largest prime dividing |Z(K)|.
OUTF := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g11/C1v_rev_zaut.out";
PrintTo(OUTF, "");
Out := function(arg) AppendTo(OUTF, Concatenation(List(arg, String)), "\n"); end;
tot := 0; bad := 0; strict := 0;
for n in Difference([2 .. 200], [128, 192]) do
  for i in [1 .. NrSmallGroups(n)] do
    K := SmallGroup(n, i); ZK := Centre(K);
    if not IsTrivial(ZK) then
      p := Maximum(Factors(Size(ZK)));
      za := Size(Centre(AutomorphismGroup(K)));
      tot := tot + 1;
      if za > 1 and Maximum(Factors(za)) > p then bad := bad + 1; Out("BAD ", [n, i], " zp=", p, " |Z(Aut)|=", za); fi;
    fi;
  od;
  Out("order ", n, " cumulative ", tot, " bad ", bad);
od;
Out("DONE total ", tot, " bad ", bad);
QUIT;

# Double-automorphism test for the 27 gap groups with |G|<=511, |Z|=p,
# |Aut|=p|G|, |Z(Aut)|=p and a unique quotient C_p.
# A 2-cycle requires |Aut(Aut G)| = |G| and Aut(Aut G) ~ G, not ~ Aut G.
outdir := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/";
out := Concatenation(outdir, "O3_check3.out");
pairs := [
  [272, 28], [320, 1581], [320, 1582], [342, 1],
  [384, 569], [384, 570], [384, 574], [384, 575], [384, 576], [384, 577],
  [384, 578], [384, 579], [384, 613], [384, 614],
  [432, 233], [432, 247], [432, 248], [432, 251],
  [480, 961], [480, 962], [480, 963], [480, 964], [480, 965], [480, 966],
  [486, 15], [500, 9], [504, 58]
];
PrintTo(out, "GAP ", GAPInfo.Version, " double Aut on ", Length(pairs), " groups\n");
ncycle := 0;
for pair in pairs do
  n := pair[1];
  i := pair[2];
  t0 := Runtime();
  G := SmallGroup(n, i);
  A := Image(IsomorphismPermGroup(AutomorphismGroup(G)));
  B := AutomorphismGroup(A);
  sb := Size(B);
  ms := Runtime() - t0;
  if sb <> n then
    AppendTo(out, "REJECT ", n, " ", i, " |Aut2|=", sb, " != ", n, " ms=", ms, "\n");
  else
    Q := Image(IsomorphismPermGroup(B));
    back := IsomorphismGroups(Q, G) <> fail;
    same := IsomorphismGroups(Q, A) <> fail;
    ms := Runtime() - t0;
    if back and not same then
      ncycle := ncycle + 1;
      AppendTo(out, "CYCLE ", n, " ", i, " ms=", ms, "\n");
    else
      AppendTo(out, "REJECT_ISO ", n, " ", i, " back=", back, " fixed=", same, " ms=", ms, "\n");
    fi;
  fi;
od;
AppendTo(out, "DONE cycles=", ncycle, "\n");
QUIT;

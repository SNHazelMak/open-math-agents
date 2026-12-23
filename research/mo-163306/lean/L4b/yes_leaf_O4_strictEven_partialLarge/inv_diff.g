SizeScreen([2000, 16]);;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/lean/L4b/yes_leaf_O4_strictEven_partialLarge/cand_2.g");
P := Candidate();
pc := Pcgs(P);
M := Subgroup(P, pc{Concatenation([1, 2], [5..13])});
N := Subgroup(P, pc{[3..13]});
im := EvInv(M); inn := EvInv(N);
names := ["order", "ab", "Zab", "LCS", "DerSer", "exp", "rank", "Dab", "Frab", "UCS", "Omega", "Agemo", "C(D)", "cc"];
Print("intended match ", Number([1..14], i -> im[i] = inn[i]), "/14\n");
for i in [1..14] do
  if im[i] <> inn[i] then
    Print(i, " ", names[i], "\n  M ", im[i], "\n  N ", inn[i], "\n");
  fi;
od;
G1 := ClosureGroup(N, pc[1]);
G2 := ClosureGroup(N, pc[2]);
G3 := ClosureGroup(N, pc[1] * pc[2]);
igs := List([G1, G2, G3], EvInv);
Print("|G| ", List([G1, G2, G3], Size), "\n");
for a in [1..3] do
  for b in [a+1..3] do
    Print("G", a, "G", b, " ", Number([1..14], i -> igs[a][i] = igs[b][i]), "/14\n");
  od;
od;
for i in [1..14] do
  if not (igs[1][i] = igs[2][i] and igs[1][i] = igs[3][i]) then
    Print("Gdiff ", i, " ", names[i], "\n");
  fi;
od;
Print("DIFF done\n");
QUIT;

out := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g10/O3_ver1_complete.out";
PrintTo(out, "start\n");
for H in [SymmetricGroup(4), SymmetricGroup(5), SmallGroup(42,1), SmallGroup(20,3), SymmetricGroup(6)] do
  K := DirectProduct(H, CyclicGroup(2));
  A := Image(IsomorphismPermGroup(AutomorphismGroup(K)));
  AppendTo(out, "H=", StructureDescription(H), " |H|=", Size(H), " |OutH|=", Size(AutomorphismGroup(H))/Size(H),
    " |Hom(H,C2)|=", 2^Number(AbelianInvariants(H), x -> x mod 2 = 0), " |AutK|=", Size(A), " AutK~K=", IsomorphismGroups(A, Image(IsomorphismPermGroup(K))) <> fail, "\n");
od;
AppendTo(out, "DONE\n");
QUIT;

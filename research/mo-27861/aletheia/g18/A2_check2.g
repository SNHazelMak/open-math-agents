Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();

K := SymmetricGroup(3);
A1 := AutSucc(K);
if Size(K) <> 6 or not IsTrivial(Centre(K)) or
   SafeId(A1) <> SafeId(K) or
   AbelianInvariants(K / DerivedSubgroup(K)) <> [2] then
  Error("minimum complete base control");
fi;

D := DihedralGroup(8);
if Size(D) <> 8 or Size(AutSucc(D)) <> 8 or
   SafeId(AutSucc(D)) <> IdGroup(D) then
  Error("binary direct-factor control");
fi;

if 128*2^11 <> 262144 or 6*3^9 <> 118098 or
   6*2^22 <> 25165824 then
  Error("direct-case controls");
fi;

Print("A2 complete-base control: |K|=",Size(K),", K^ab=C2\n");
Print("A2 all-direct alternatives: odd=",6*3^9,
      ", binary=",128*2^11,", twisted=",6*2^22,"\n");
Print("A2 CHECK2 PASS\n");
QUIT_GAP(0);

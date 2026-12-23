Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();

b2 := 2^11;
b3 := 3^9;
bp5 := 5^8;
nilmixed := 8*b3;
directodd := 6*b3;
direct2 := 128*b2;
twisted2 := 6*2^22;
nondirect := 18432;

if b2 <> 2048 or b3 <> 19683 or bp5 <= b3 then
  Error("odd/even p-group arithmetic");
fi;
if nilmixed <> 157464 then Error("mixed nilpotent arithmetic"); fi;
if directodd <> 118098 then Error("direct odd arithmetic"); fi;
if direct2 <> 262144 then Error("direct binary arithmetic"); fi;
if twisted2 <> 25165824 then Error("twisted arithmetic"); fi;
if Minimum([directodd,direct2,twisted2]) <> 118098 then
  Error("all-direct minimum");
fi;
if not (b2 < nondirect and nondirect < b3 and
        b3 < directodd and directodd < nilmixed and
        nilmixed < direct2 and direct2 < twisted2) then
  Error("threshold ordering");
fi;
for p in [3,5,7,11,13] do
  bound := p^8;
  if p = 3 then bound := 3^9; fi;
  if bound < b2 or (p = 3 and bound <= nondirect) then
    Error("odd-prime ordering");
  fi;
od;

Print("A2 p-group bounds: 2=",b2,", 3=",b3,", 5+ >=",bp5,"\n");
Print("A2 mixed/direct/nondirect: ",nilmixed,", ",directodd,", ",nondirect,"\n");
Print("A2 twisted Kx bound: ",twisted2,"\n");
Print("A2 CHECK1 PASS\n");
QUIT_GAP(0);

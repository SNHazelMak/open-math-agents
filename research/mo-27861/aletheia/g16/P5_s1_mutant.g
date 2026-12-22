Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

P := PcGroupCode(83249150839585634398777855942198262,512);
centreP := Center(P);
quotientP := P/centreP;
expectedI := SmallGroup(16,3);
expectedCentre := SmallGroup(32,1);

if Size(P) <> 512 then
  ScreenFail("sharp example order");
fi;
if IsomorphismGroups(quotientP,expectedI) = fail then
  ScreenFail("sharp example quotient");
fi;
if IsomorphismGroups(centreP,expectedCentre) = fail then
  ScreenFail("sharp example centre");
fi;
if IdGroup(quotientP) <> [16,3] then
  ScreenFail("sharp quotient id");
fi;
if IdGroup(centreP) <> [32,1] then
  ScreenFail("sharp centre id");
fi;

A := AutSucc(P);
B := AutSucc(A);
eP := Exponent(Center(P));
eA := Exponent(Center(A));
eB := Exponent(Center(B));

if Size(A) <= 1024 then
  ScreenFail("mutant strict automorphism lower bound");
fi;
if Size(A) <> 1024 or Size(B) <> 24576 then
  ScreenFail("sharp automorphism orders");
fi;
if eP <> 32 or eA <> 32 or eB <> 8 then
  ScreenFail("sharp centre exponents");
fi;
if not (eA = eP and eP > eB) then
  ScreenFail("sharp exponent branch");
fi;
if IsomorphismGroups(P,A) <> fail
   or IsomorphismGroups(P,B) <> fail
   or IsomorphismGroups(A,B) <> fail then
  ScreenFail("initial tower periodicity");
fi;

ScreenPass();

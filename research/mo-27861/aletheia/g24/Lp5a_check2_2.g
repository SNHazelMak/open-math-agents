Read("../screenlib.g");; ScreenSelfTest();; Read("../g22/Lpg3_ids.g");; Read("Lp5a_lib.g");;
for b in LPG3_IDS do if b[1]=128 then Lp5aRun(128,b[2]{[1401..2066]}); fi; od;
ScreenPass();


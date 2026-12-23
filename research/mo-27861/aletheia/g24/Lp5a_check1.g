Read("../screenlib.g");; ScreenSelfTest();; Read("../g22/Lpg3_ids.g");; Read("Lp5a_lib.g");;
for b in LPG3_IDS do if b[1]<=64 then Lp5aRun(b[1],b[2]); fi; od;
ScreenPass();


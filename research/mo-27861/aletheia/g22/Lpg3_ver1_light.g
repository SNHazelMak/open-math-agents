rootV := "/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g22/";;
Read(Concatenation(rootV,"Lpg3_lib.g"));;
Read(Concatenation(rootV,"Lpg3_run.g"));;
ScreenSelfTest();
Print("729 catalogue size ",NumberSmallGroups(729),"\n");
extraV := [];;
for jV in [401..NumberSmallGroups(729)] do
    aV := Size(AutomorphismGroup(SmallGroup(729,jV)));
    if aV = 3^LogInt(aV,3) then
        Print("Extra 729 id ",jV," Aut size ",aV,"\n");
        Add(extraV,jV);
    fi;
od;
Lpg3Run(729,extraV,false);
Lpg3Run(128,[59,74,110,116,146,60,72,117,120,123,141,144,121,124,127,136,139],false);
Lpg3Run(64,[18,25,33,35],true);
Lpg3Run(128,[59,127],true);
Lpg3Run(729,[90],true);
ScreenPass();

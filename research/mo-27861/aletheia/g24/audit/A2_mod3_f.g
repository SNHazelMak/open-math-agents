Read("A2_modlib2.g");;
for W in Concatenation(AllSmallGroups(9),AllSmallGroups(27)) do A2Test(W,3,4); Print("PROGRESS ",IdGroup(W)," ",A2Counts,"\n"); od;
if A2Counts[3]=0 then ScreenFail("vacuous"); fi;
ScreenPass();


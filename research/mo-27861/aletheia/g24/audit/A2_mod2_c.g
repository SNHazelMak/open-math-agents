Read("A2_modlib2.g");;
for W in Concatenation(AllSmallGroups(9),AllSmallGroups(27)) do A2Test(W,3,4); od; for W in AllSmallGroups(81) do A2Test(W,3,3); od;
Print("COUNTS [triples,equality,eq-lines,offeq-nonfree,Z1>n] ",A2Counts,"\n");
if A2Counts[3]=0 then ScreenFail("vacuous"); fi;
ScreenPass();


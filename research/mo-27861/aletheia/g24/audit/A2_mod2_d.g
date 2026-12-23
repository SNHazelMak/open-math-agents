Read("A2_modlib2.g");;
for W in Concatenation(AllSmallGroups(4),AllSmallGroups(16)) do A2Test(W,2,4); od;
Print("COUNTS [triples,equality,eq-lines,offeq-nonfree,Z1>n] ",A2Counts,"\n");
if A2Counts[3]=0 then ScreenFail("vacuous"); fi;
ScreenPass();


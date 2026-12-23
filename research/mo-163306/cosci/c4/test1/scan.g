Read("cosci/c4/test1/lib.g");;
for n4 in [16,32,64] do Scan4(n4,[1..NumberSmallGroups(n4)],45000);od;
for n4 in [128,256] do Scan4(n4,Archive2(n4),75000);od;
Scan4(512,Concatenation([[128,560],[256,1736],[256,3755]],List([0..99],i->1+9973*i)),50000);

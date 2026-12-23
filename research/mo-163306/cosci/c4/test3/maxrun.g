Read("cosci/c4/test3/max.g");;
for n3 in [16,32,64,128] do Sweep3(n3,Archive2(n3),60000);Print(Stats3,"\n");od;
Sweep3(256,Concatenation([1736,3755],Difference(Archive2(256),[1736,3755])),100000);
Print(Stats3,"\n");
Sweep3(512,Ids3,125000);Print(Stats3,"\n");

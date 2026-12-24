SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
for n in [16,32,64,128] do FRun(n,[1..NumberSmallGroups(n)],P->true);od;
QUIT;

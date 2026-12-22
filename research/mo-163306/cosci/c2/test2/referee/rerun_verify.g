SizeScreen([4000,24]);;
SkipVerify2:=true;;
Read("cosci/c2/test2/verify.g");;
for n2 in [16,32,64,128] do Test2(n2,[1..NumberSmallGroups(n2)],110000);od;
Test2(512,[[128,560],[256,1736],[256,3755]],60000);
QUIT;

Read("cosci/c1/test1/bases.g");;
out4:=[];;
for n4 in [16,32,64,128] do
 Append(out4,H4Base(n4,[1..NumberSmallGroups(n4)],64));
od;
PrintTo("cosci/c1/test1/parents.dat","parents4:=",out4,";;\n");
QUIT;

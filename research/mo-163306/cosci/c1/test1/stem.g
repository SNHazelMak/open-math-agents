Read("cosci/c1/test1/bases.g");;
Read("cosci/c1/test1/coho.g");;
Read("cosci/c1/test1/parents.dat");;
list4:=[];;
for id4 in Set(parents4,x->x[2]) do
 Append(list4,H4Check(Filtered(parents4,x->x[2]=id4)));
od;
Print("total ",Collected(list4),"\n");
QUIT;

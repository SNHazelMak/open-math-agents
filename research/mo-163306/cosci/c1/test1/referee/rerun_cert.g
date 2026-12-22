## Referee rerun of the author's parents.g + cert.g pipeline without overwriting author files.
Read("cosci/c1/test1/bases.g");;
fresh4:=[];;
for n4 in [16,32,64,128] do
 Append(fresh4,H4Base(n4,[1..NumberSmallGroups(n4)],64));
od;
OnlyCert:=true;;
Read("cosci/c1/test1/cert.g");;
Print("fresh parents equal stored parents.dat: ",fresh4=parents4," count ",Length(fresh4),"\n");
rows4:=[];;
for id4 in Set(fresh4,x->x[2]) do
 Append(rows4,CheckAll4(Filtered(fresh4,x->x[2]=id4)));
od;
Print("total ",Collected(rows4),"\n");
Assert(0,Length(rows4)=1209 and not "unresolved" in rows4);
Print("CERT OK\n");
QUIT;

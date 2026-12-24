SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
FCheck:=function(p,id,m,n,s) local q,a; q:=FData(p,m,n); s.case2:=s.case2+1; a:=Number(q.G,g->FInv(g)>FInv(n));s.counts[a+1]:=s.counts[a+1]+1; if a=3 and s.counts[4]<=3 then Print("all-ext ",Size(p)," ",id," ",IdGroup(m),"\n");fi;end;;for size in [16,32,64,128] do FRun(size,[1..NumberSmallGroups(size)],p->true);od; FF256(1,56092,p->Length(AbelianInvariants(p))=3);
QUIT;

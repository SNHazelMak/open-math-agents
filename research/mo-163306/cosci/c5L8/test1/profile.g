SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
FCheck:=function(P,id,M,N,s) local q; q:=FData(P,M,N);if Length(Set(q.G,FInv))=1 and ForAll(q.C,c->IdGroup(c)=IdGroup(M)) then s.case2:=s.case2+1; if Length(Set(q.G,g->Collected(List(AsList(g),Order))))=1 then s.FFeq:=s.FFeq+1;fi;fi;end;;FF256(1,56092,P->Length(AbelianInvariants(P))=3);
QUIT;

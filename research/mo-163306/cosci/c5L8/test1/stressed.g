SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
FCheck:=function(P,id,M,N,s) local q,V,vec,j,k; q:=FData(P,M,N); V:=Concatenation([N],q.C); vec:=List([1..4],j->Length(Set(Difference([1..4],[j]),k->IdGroup(ClosureGroup(V[j],V[k])))));if Length(Set(vec))>1 then s.case2:=s.case2+1;Print("mixed ",id," ",vec," C ",List(V,x->IdGroup(x)[2])," edges ",List(q.G,x->IdGroup(x)[2]),"\n");fi;end;; FRun(128,[1..2328],P->not IsAbelian(P));
QUIT;

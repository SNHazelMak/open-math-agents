SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
FNew:=function(P,id,M,N,s) local D,T,x,W,q; D:=Intersection(M,N);q:=FData(P,M,N);s.case2:=s.case2+1; W:=FBS(N); T:=Filtered(Elements(N),x->x^2=One(N) and not x in D and ForAll(GeneratorsOfGroup(D),d->Comm(d,x)=One(N))); if T=[] then return;fi;s.central:=s.central+1;Assert(0,Size(Omega(M,2,1))=2*Size(Omega(D,2,1)));Assert(0,ForAny(GeneratorsOfGroup(FBS(Omega(M,2,1))),x->not x in D));if IsSubgroup(D,W) then s.small:=s.small+1; Assert(0,ForAny(q.G,g->IsSubgroup(Centre(g),W)));fi;end;; FCheck:=FNew;; for n in [16,32,64,128] do FRun(n,[1..NumberSmallGroups(n)],P->true);od; FF256(1,56092,P->Length(AbelianInvariants(P))=3); FRun(512,[1044,1045,1076,1647,2052,2053,2071],P->true);
QUIT;

SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c5L8/test1/cand_512.g");; r:=Control512();;p:=r[1];;m:=r[2];;n:=r[3];; Assert(0,Size(p)=512 and IsNormal(p,m) and IsNormal(p,n) and ClosureGroup(m,n)=p and AbelianInvariants(p/m)=[4] and AbelianInvariants(p/n)=[2,2]);;q:=FData(p,m,n);; a:=Concatenation([m,n],q.C,q.G);; Assert(0,IsomorphismGroups(m,n)<>fail and ForAll(q.C,x->IsomorphismGroups(m,x)=fail));;Print("M,N,C,G ",List(a,IdGroup)," B sizes ",List(a,x->Size(FBS(x)))," inv ",List(a,FInv)," derived ",List(a,x->Size(DerivedSubgroup(x))),"\n");
QUIT;

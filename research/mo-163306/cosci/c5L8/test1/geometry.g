SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("cosci/c5L8/test1/cand_frame.g");;Read("cosci/c5L8/test1/cand_isolation.g");;Read("cosci/c5L8/test1/cand_512.g");; for a in [FrameControl(),IsolationControl(),Control512()] do p:=a[1];m:=a[2];n:=a[3];q:=FData(p,m,n);d:=q.D;w:=FBS(n);Print("order ",Size(p)," rank ",Length(AbelianInvariants(p))," U,W,R,S ",List([m,n,p,d],x->Size(FBS(x)))," W in D ",IsSubgroup(d,w)," fixed ",List(q.G,g->Size(Intersection(w,Centre(g))))," exterior ",List(q.G,g->FInv(g)-FInv(n)),"\n");od;
QUIT;

SizeScreen([4000,24]);;
Read("cosci/c5L8/test1/ff.g");;
Read("lean/L3/yes_leaf_O6/cand_10.g");; x:=O6Mark11();; Read("cosci/c1/test1/cand_stem.g");; p:=Candidate();; a:=Pcgs(p);; y:=[p,Subgroup(p,a{[1,2,4,5,6,7,8,10,11,12]}),Subgroup(p,a{[3..12]})];; for w in [x,y] do P:=w[1];M:=w[2];N:=w[3]; q:=FData(P,M,N); Print("control ",Size(P)," inv ",List(Concatenation([M,N],q.C,q.G),FInv)," center ",List(Concatenation([M,N],q.C,q.G),g->Size(FBS(g))),"\n");Print("M iso ",List(Concatenation([N],q.C),g->IsomorphismGroups(M,g)<>fail),"\n");od;
QUIT;

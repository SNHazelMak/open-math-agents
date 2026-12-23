Read("evolve/evaluate.g");
Read("lean/L2/yes_leaf_O6/inspect.g");
Read("lean/L4b/yes_leaf_O5d_1/cand_10.g");
dat:=O5Cand10();
p:=dat[1]; m:=dat[2]; n:=dat[3]; d:=Intersection(m,n);
gs:=List(dat[4],x->ClosureGroup(n,x));
xs:=Concatenation([p,d,m,n],gs);
ex:=O6Extrema(p,xs);
cent:=List(xs,x->Omega(Centre(x),2,1));
hh:=List(ex,t->t[2]); kk:=List(ex,t->t[3]);
Print("dP ",RankPGroup(p)," |S/U| ",Size(cent[2])/Size(cent[3]),
  " HMproj ",Index(hh[3],Intersection(hh[3],d)),
  " HNproj ",Index(hh[4],Intersection(hh[4],d)),
  " HGproj ",List([5..7],i->Index(hh[i],Intersection(hh[i],n))),
  " diff bottoms ",Length(Set(kk{[5..7]})),
  " CD ",List(ex,t->[t[1],Size(t[2]),Size(t[3])]),"\n");
QUIT;

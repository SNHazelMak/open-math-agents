Read("evolve/evaluate.g");
Read("lean/L2/yes_leaf_O6/inspect.g");
Read("lean/L4b/yes_leaf_O5d_1/cand_1.g");
p:=O6Mark11()[1];
Ms:=EvKernelsToC4(p);
tt:=EvTriples(p); maxsub:=tt[1]; triples:=tt[2];
Ns:=List(triples,t->t[1]);
xs:=Concatenation([p],maxsub,Ns,Ms);
ex:=O6Extrema(p,xs);
offn:=1+Length(maxsub); offm:=offn+Length(Ns);
R:=Omega(Centre(p),2,1); hits:=0;
Print("max ",Length(maxsub)," N ",Length(Ns)," M ",Length(Ms),"\n");
for j in [1..Length(triples)] do
  n:=Ns[j]; G:=List(triples[j][2],i->maxsub[i]);
  W:=Omega(Centre(n),2,1); hn:=ex[offn+j][2];
  hG:=List(triples[j][2],i->ex[1+i][2]);
  if Index(W,R)<>2 or ForAny(G,g->Index(W,Centralizer(W,g))<>2) then continue; fi;
  if not ForAll(hG,h->IsSubset(n,h)) then continue; fi;
  for i in [1..Length(Ms)] do
    m:=Ms[i]; if Size(ClosureGroup(m,n))<>Size(p) then continue; fi;
    d:=Intersection(m,n); hm:=ex[offm+i][2];
    if Index(hm,Intersection(hm,d))<>4 or
       Index(hn,Intersection(hn,d))<>2 then continue; fi;
    if Index(Omega(Centre(d),2,1),Omega(Centre(m),2,1))<4 then continue; fi;
    hits:=hits+1;
    Print("hit ",hits," N ",j," Gidx ",triples[j][2]," M ",i,
      " score ",Float(EvMatch(EvInv(m),EvInv(n))),"\n");
  od;
od;
Print("hits ",hits,"\n");
QUIT;

Read("evolve/evaluate.g");
Read("lean/L2/yes_leaf_O6/inspect.g");
Read("lean/L4b/yes_leaf_O5d_1/cand_1.g");
dat:=O6Mark11();
p:=dat[1]; n:=dat[3]; gs:=List(dat[4],x->ClosureGroup(n,x));
Ms:=Filtered(EvKernelsToC4(p),m->Size(ClosureGroup(m,n))=Size(p));
Ds:=List(Ms,m->Intersection(m,n));
xs:=Concatenation([p,n],gs,Ms,Ds);
ex:=O6Extrema(p,xs);
hn:=ex[2][2]; hg:=List([3..5],i->ex[i][2]);
Print("Ms ",Length(Ms)," b1 ",ForAll(hg,h->IsSubset(n,h)),
  " W/R ",Size(Omega(Centre(n),2,1))/Size(Omega(Centre(p),2,1)),
  " dW ",List(gs,g->Index(Omega(Centre(n),2,1),
    Centralizer(Omega(Centre(n),2,1),g))),"\n");
for i in [1..Length(Ms)] do
  hm:=ex[5+i][2]; d:=Ds[i]; m:=Ms[i];
  su:=Size(Omega(Centre(d),2,1))/Size(Omega(Centre(m),2,1));
  hp:=Index(hm,Intersection(hm,d));
  ni:=Index(hn,Intersection(hn,d));
  mm:=EvMatch(EvInv(m),EvInv(n));
  if hp=4 or su>=4 then
    Print("i ",i," hp ",hp," ni ",ni," srat ",su," MN ",Float(mm),
      " center ",[Size(Centre(m)),Size(Centre(n))],"\n");
  fi;
od;
QUIT;

# Run from the problem directory with GAP, after reading evaluate.g.
Read("lean/L2/yes_leaf_O6/validate.g");
Read("lean/L2/yes_leaf_O6/inspect.g");
O6Detail:=function(j)
  local data,p,m,n,d,gs,ex,xs,lifts,h,k,comm,inv,x,counts;
  Read(Concatenation("lean/L2/yes_leaf_O6/cand_",String(j),".g"));
  data:=CallFuncList(ValueGlobal(Concatenation("O6Mark",String(j))),[]);
  O6Validate(data);
  p:=data[1]; m:=data[2]; n:=data[3]; d:=Intersection(m,n);
  gs:=List(data[4],x->ClosureGroup(n,x));
  xs:=Concatenation([m,n],gs);
  ex:=O6Extrema(p,Concatenation(xs,[d]));
  h:=List(ex,e->e[2]); k:=List(ex,e->e[3]);
  comm:=List([1..5],i->CommutatorSubgroup(k[i],xs[i]));
  lifts:=List([1..3],i->First(GeneratorsOfGroup(h[i+2]),x->not x in n));
  Assert(0,ForAll([1..3],i->data[4][i] in h[i+2]));
  inv:=x->Number(AsList(x),y->y^2=One(p));
  counts:=List(xs,inv);
  Print("Candidate ",j,"; H_D abelian ",IsAbelian(h[6]),"; top lift image orders ",
        List(lifts,x->Order(Image(NaturalHomomorphismByNormalSubgroup(p,m),x))),
        "; [K_X,X] (M,N,Gs) ",List(comm,x->AsList(x)),
        "; element counts including identity ",counts,"; outside N ",counts{[3..5]}-counts[2],"\n");
  Print("Omega sizes ",List(xs,x->Size(Omega(x,2,1))),
        "; |H_X'|, |gamma3(H_X)| ",
        List(h,x->[Size(DerivedSubgroup(x)),Size(CommutatorSubgroup(DerivedSubgroup(x),x))]),
        "; |K_X^2| ", List(k,x->Size(Agemo(x,2))),"\n");
  Print("action images on N^ab ",
        List(gs,g->Index(CommutatorSubgroup(n,g),DerivedSubgroup(n))),"\n");
end;
for O6j in [10,11,12] do O6Detail(O6j); od;

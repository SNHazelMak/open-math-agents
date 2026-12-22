# F5: an order-three-equivariant central quotient of the F4 fibre product.
F5Build := function(P0,N0,M0,z,kind)
  local D0,h,Q,x,y,s,A,e,lift,k,ker,gs,p,P,N,W,q;
  D0 := Intersection(M0,N0);
  if not z in Intersection(D0,Centre(P0)) or Order(z)<>2 then
    Error("z must be a central involution in D0");
  fi;
  h := NaturalHomomorphismByNormalSubgroup(P0,D0);
  Q := Image(h);
  x := First(Image(h,N0),a->Order(a)=4);
  y := MinimalGeneratingSet(Image(h,M0));
  s := GroupHomomorphismByImages(Q,Q,[x,y[1],y[2]],[x,y[2],y[1]*y[2]]);
  A := DirectProduct(P0,P0,P0);
  e := List([1..3],i->Embedding(A,i));
  lift := a->PreImagesRepresentative(h,a);
  ker := Concatenation(List(GeneratorsOfGroup(D0),d->List(e,f->Image(f,d))));
  gs := List([x,y[1],y[2]], a->Image(e[1],lift(a))*
        Image(e[2],lift(Image(s,a)))*Image(e[3],lift(Image(s,Image(s,a)))));
  P := Subgroup(A,Concatenation(ker,gs));
  N := Subgroup(P,Concatenation(ker,[gs[1]]));
  k := List(e,f->Image(f,z));
  if kind="diag" then W := Subgroup(P,[Product(k)]);
  elif kind="even" then W := Subgroup(P,[k[1]*k[2],k[2]*k[3]]);
  else Error("expected diag or even"); fi;
  q := NaturalHomomorphismByNormalSubgroup(P,W);
  return [Image(q), Image(q,N)];
end;

Candidate := function()
  local P0,N0,M0,D0,z;
  P0 := SmallGroup(64,56);
  for N0 in Filtered(NormalSubgroups(P0), U->Index(P0,U)=4 and
                     IsElementaryAbelian(P0/U)) do
    for M0 in Filtered(NormalSubgroups(P0), U->Index(P0,U)=4 and
                       IsCyclic(P0/U)) do
      D0 := Intersection(N0,M0);
      if Index(P0,D0)=16 and IdGroup(M0)=IdGroup(N0) then
        z := First(Intersection(D0,Centre(P0)),u->Order(u)=2);
        if z<>fail then return F5Build(P0,N0,M0,z,"diag")[1]; fi;
      fi;
    od;
  od;
  Error("fixed base group does not admit the stated input");
end;

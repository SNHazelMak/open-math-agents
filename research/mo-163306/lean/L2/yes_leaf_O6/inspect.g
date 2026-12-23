# Read evolve/evaluate.g and one candidate first, then call O6Inspect(O6Mark1()) etc.
# The extrema of a normal section are P-normal. Work on P-conjugacy classes:
# the core of C_P(x) is the centralizer of the entire class of x.
O6Extrema := function(p,xs)
  local cl,reps,sz,rows,row,j,lat,all,mask,weight,duals,i,ix,
        inds,wt,m,top,bot,sub,res,tt,k;
  cl := ConjugacyClasses(p);
  reps := List(cl,Representative);
  sz := List(cl,Size);
  rows := [];
  for j in [1..Length(cl)] do
    row := Core(p,Centralizer(p,reps[j]));
    Add(rows,List(reps,r->r in row));
  od;
  all := BlistList(reps,reps);
  lat := [all];
  for row in Set(rows) do
    lat := Union(lat,List(lat,a->IntersectionBlist(a,row)));
  od;
  weight := a->Sum(ListBlist(sz,a));
  duals := [];
  for row in lat do
    tt := ShallowCopy(all);
    for k in ListBlist(rows,row) do IntersectBlist(tt,k); od;
    Add(duals,tt);
  od;
  sub := a->Subgroup(p,ListBlist(reps,a));
  res := [];
  for k in xs do
    mask := List(reps,r->r in k);
    ix := List(lat,a->IntersectionBlist(mask,a));
    wt := List([1..Length(lat)],i->weight(ix[i])*weight(IntersectionBlist(mask,duals[i])));
    m := Maximum(wt);
    inds := Filtered([1..Length(lat)],i->wt[i]=m);
    SortBy(inds,i->weight(ix[i]));
    top := sub(ix[Last(inds)]); bot := sub(ix[inds[1]]);
    Assert(0,Size(top)*Size(bot)=m and Centralizer(k,top)=bot);
    Add(res,[m,top,bot]);
  od;
  return res;
end;

O6Inspect := function(data)
  local p,m,n,d,gg,xs,v,cent,hh,kk,ex;
  p:=data[1]; m:=data[2]; n:=data[3]; d:=Intersection(m,n);
  gg:=List(data[4],x->ClosureGroup(n,x));
  xs:=Concatenation([p,d,m,n],gg);
  Assert(0,IsNormal(p,m) and IsNormal(p,n) and AbelianInvariants(p/m)=[4] and
    AbelianInvariants(p/n)=[2,2] and Index(p,d)=16 and Length(Set(gg))=3);
  cent:=List(xs,x->Omega(Centre(x),2,1));
  Print("P D M N Gs: |X'|, class, d, |OmegaZ|, |Phi|, |[D,X] Phi(N)/Phi(N)| ",
    List(xs,x->[Size(DerivedSubgroup(x)),NilpotencyClassOfGroup(x),RankPGroup(x),
    Size(Omega(Centre(x),2,1)),Size(FrattiniSubgroup(x)),
    Index(ClosureGroup(CommutatorSubgroup(d,x),FrattiniSubgroup(n)),FrattiniSubgroup(n))]),"\n");
  Print("U,W in D ",List(cent{[3,4]},x->IsSubset(d,x)),"; [W:R], [W:W^v], [S:U] ",
    [Size(cent[4])/Size(cent[1]),List(gg,x->Index(cent[4],Centralizer(cent[4],x))),
    Size(cent[2])/Size(cent[3])],"; |M' meet N'| ",Size(Intersection(DerivedSubgroup(m),DerivedSubgroup(n))),"\n");
  v:=List(xs{[3..7]},EvInv);
  Print("MN mismatches ",Filtered([1..14],i->v[1][i]<>v[2][i]),
    "; G mismatches ",Filtered([1..14],i->Length(Set(v{[3..5]},t->t[i]))>1),"\n");
  Print("MN ab, centre, LCS, Phi ", List(v{[1,2]},t->t{[2,3,4,9]}),"\n");
  ex:=O6Extrema(p,xs);
  hh:=List(ex,t->t[2]); kk:=List(ex,t->t[3]);
  Print("CD m,H,K ",List(ex,t->[t[1],Size(t[2]),Size(t[3])]),
    " distinct bottoms ",Length(Set(kk{[5..7]})),
    " top projections ",[Index(hh[3],Intersection(hh[3],d)),Index(hh[4],Intersection(hh[4],d))],
    " |[K_X,X]| ",List([3..7],i->Size(CommutatorSubgroup(kk[i],xs[i]))),"\n");
end;

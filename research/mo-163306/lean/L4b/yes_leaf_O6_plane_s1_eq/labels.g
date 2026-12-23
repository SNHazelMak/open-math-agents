# Test the CD label containment argument independently of the witness assumptions.
SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
O6EqLabels := function(g)
  local centralizers,lattice,c,maximum,dual,labels,i,j,k,a,e,h,target,
        label,total,cyclic,t,mid,jump;
  centralizers:=Set(Elements(g),x->Centralizer(g,x));
  lattice:=[g];
  for c in centralizers do
    lattice:=Set(Concatenation(lattice,List(lattice,x->Intersection(c,x))));
  od;
  maximum:=Maximum(List(lattice,x->Size(x)*Size(Centralizer(g,x))));
  lattice:=Filtered(lattice,x->Size(x)*Size(Centralizer(g,x))=maximum);
  SortBy(lattice,Size);
  dual:=List(lattice,x->Centralizer(g,x));
  h:=Last(lattice);
  labels:=[];
  for i in [1..Length(lattice)] do
    for j in [i+1..Length(lattice)] do
      if IsSubset(lattice[j],lattice[i]) and
          not ForAny([i+1..j-1],k->IsSubset(lattice[j],lattice[k])
                  and IsSubset(lattice[k],lattice[i])) then
        label:=CommutatorSubgroup(lattice[j],dual[i]);
        Assert(0,Size(label)>1);
        Add(labels,label);
      fi;
    od;
  od;
  total:=0; cyclic:=0;
  for i in [1..Length(lattice)] do
    a:=lattice[i]; e:=dual[i];
    if not IsSubset(a,e) or a=h then continue; fi;
    target:=ClosureGroup(DerivedSubgroup(a),CommutatorSubgroup(h,e));
    Assert(0,ForAll(labels,x->IsSubset(target,x)));
    total:=total+1;
    if Index(h,a)>=4 and IsNormal(h,a) and IsCyclic(h/a) then
      t:=First(h,x->not x^(Index(h,a)/2) in a);
      jump:=2;
      while jump<Index(h,a) do
        mid:=ClosureGroup(a,t^jump);
        Assert(0,mid in lattice and
          Size(CommutatorSubgroup(mid,e))=Index(h,a)/jump);
        jump:=2*jump;
      od;
      if Index(h,a)=4 then
        Assert(0,CommutatorSubgroup(mid,e)=CommutatorSubgroup(h,Centralizer(g,mid)));
      fi;
      cyclic:=cyclic+1;
    fi;
  od;
  return [Length(labels),total,cyclic];
end;;
for ordEq in [8,16,32,64] do
  Print(ordEq,": covers, proper anchors, cyclic sections ",
    Sum([1..NrSmallGroups(ordEq)],i->O6EqLabels(SmallGroup(ordEq,i))),"\n");
od;
O6EqLong := function()
  local y,p,t,a,e,sizes;
  # A nonabelian anchor D8 x C32, acted on by fifth powers on C32.
  y:=PermList(List([0..31],j->(j+1) mod 32+1));
  t:=PermList(List([0..31],j->(5*j) mod 32+1));
  p:=DirectProduct(DihedralGroup(IsPermGroup,8),Group(y,t));
  t:=Image(Embedding(p,2),t);
  a:=ClosureGroup(Image(Embedding(p,1)),Image(Embedding(p,2),y));
  e:=Centre(a);
  Assert(0,not IsAbelian(a) and IsCyclic(p/a) and Index(p,a)=8);
  sizes:=List([1,2,4,8],j->Size(CommutatorSubgroup(e,Group(t^j))));
  Assert(0,sizes=[8,4,2,1]);
  Print("cyclic-eight nonabelian anchor: ",sizes,"\n");
end;;
O6EqLong();
QUIT;

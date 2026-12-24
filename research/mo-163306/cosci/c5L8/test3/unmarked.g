SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("lean/L3/yes_leaf_O6/cand_10.g");;
UnmarkedScreen:=function()
  local da,p,q,s,z,v,pi,ps,tau,roots,h,g,f,inv,sig,x,j,u,types,coords,sq,vals;
  da:=O6Mark11(); p:=da[1]; s:=ClosureGroup(Centre(da[2]),Centre(da[3]));
  q:=p/s; z:=Centre(q); pi:=NaturalHomomorphismByNormalSubgroup(q,z); v:=Image(pi);
  ps:=Pcgs(q);
  Assert(0,IsElementaryAbelian(z) and Size(v)=16 and IsElementaryAbelian(v));
  tau:=Image(pi,Subgroup(q,ps{[1,2,3]})); # even hyperplane
  Assert(0,Index(v,tau)=2);
  f:=DerivedSubgroup(q);
  Assert(0,Size(f)=8 and IsSubset(z,f));
  Assert(0,ForAll(AsList(q),x->(x^2 in f)=(Image(pi,x) in tau)));
  roots:=Set(Filtered(AsList(q),x->x^2=One(q)),x->Image(pi,x));
  Assert(0,Length(roots)=3 and IsSubset(tau,roots));
  Print("Involution image size including identity ",Length(roots),"\n");
  coords:=List([0..15],j->List([0..3],i->QuoInt(j,2^i) mod 2));
  sq:=List(coords,a->Product([1..4],i->ps[i]^a[i])^2);
  vals:=List(sq,x->Sum([1..4],i->ExponentsOfPcElement(ps,x)[[7,8,9,5][i]]*2^(i-1)));
  Print("Square map, input bits 1,2,3,4 and output bits 7,8,9,5 (LSB first): ",vals,"\n");
  inv:=function(g)
    local orders;
    # Ratios stable on adjoining elementary abelian factors.
    orders:=Filtered(AsList(g),x->x^2=One(g));
    return [Length(orders)/Size(g),Collected(List(orders,x->Index(g,Centralizer(g,x))))];
  end;
  sig:=function(g)
    local data;
    data:=inv(g);
    return [data[1],List(data[2],a->[a[1],a[2]/Size(g)])];
  end;
  h:=PreImage(pi,tau);
  Assert(0,IdGroup(h)=[256,27002] and Size(FrattiniSubgroup(h))=8);
  Print("Even hyperplane ",IdGroup(h)," ",sig(h),"\n");
  types:=[];
  for u in AllSubgroups(v) do
    if Size(u)<8 or u=tau then continue;fi;
    g:=PreImage(pi,u);
    if Size(FrattiniSubgroup(g))<=8 then
      j:=First([1..15],i->ForAll(AsList(u),x->(coords[i+1]*ExponentsOfPcElement(Pcgs(v),x)) mod 2=0));
      Print("Remaining projection ",IdGroup(g)," covector ",j," ",sig(g),"\n");
      Assert(0,Size(FrattiniSubgroup(g))=8);
      Assert(0,sig(g)<>sig(h));
    fi;
    Add(types,[Size(u),Size(FrattiniSubgroup(g))]);
  od;
  Print("All larger projections different from the even hyperplane ",Collected(types),"\n");
end;;
UnmarkedScreen();
QUIT;

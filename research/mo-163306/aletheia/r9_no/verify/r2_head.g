SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
start:=Runtime();;
if not IsBound(capms) then capms:=420000; fi;
if not IsBound(orders) then orders:=[16,32,64,128,256]; fi;
Fr:=FrattiniSubgroup;;
UU:=Y->ClosureGroup(Fr(Fr(Y)),CommutatorSubgroup(Fr(Y),Y));;
R:=function(Y) local F; F:=DerivedSubgroup(Y);
  return ClosureGroup(Fr(F),CommutatorSubgroup(F,Y)); end;;
Om:=Y->Omega(Y,2,1);;
lg:=n->LogInt(n,2);;
fails:=[];; counts:=rec();;
Inc:=function(nm) if not IsBound(counts.(nm)) then counts.(nm):=0; fi;
  counts.(nm):=counts.(nm)+1; end;;
Chk:=function(nm,cond,info)
  Inc(nm);
  if not cond then Add(fails,[nm,info]); Print("FAIL ",nm," ",info,"\n"); fi;
end;;
NList:=function(P)
 local phi,E,pc,d,res,S,mat,ns,gens;
 phi:=NaturalHomomorphismByNormalSubgroup(P,Fr(P)); E:=Image(phi); pc:=Pcgs(E); d:=Length(pc);
 res:=[];
 if d<2 then return res; fi;
 for S in Subspaces(GF(2)^d,2) do
   mat:=TransposedMat(BasisVectors(Basis(S)));
   ns:=NullspaceMat(mat);
   gens:=List(ns,v->PreImagesRepresentative(phi,PcElementByExponents(pc,List(v,IntFFE))));
   Add(res,ClosureGroup(Fr(P),gens));
 od;
 return res;
end;;
MList:=function(P)
 local Q0,hom,Q,ig,ords,res,a,i0,c4,z,h;
 Q0:=ClosureGroup(DerivedSubgroup(P),Agemo(P,2,2));
 hom:=NaturalHomomorphismByNormalSubgroup(P,Q0); Q:=Image(hom);
 if IsTrivial(Q) then return []; fi;
 ig:=IndependentGeneratorsOfAbelianGroup(Q); ords:=List(ig,Order);
 if not 4 in ords then return []; fi;
 c4:=CyclicGroup(IsPcGroup,4); z:=First(Elements(c4),x->Order(x)=4);
 res:=[];
 for a in Cartesian(List(ords,o->[0..o-1]*(4/o))) do
   i0:=PositionProperty(a,x->x mod 2=1);
   if i0=fail or a[i0]=3 then continue; fi;
   h:=GroupHomomorphismByImages(Q,c4,ig,List(a,x->z^x));
   Add(res,PreImage(hom,Kernel(h)));
 od;
 return res;
end;;
WMat:=function(N,B,g)
 local phi,Wg,pc,bs;
 phi:=NaturalHomomorphismByNormalSubgroup(N,B); Wg:=Image(phi); pc:=Pcgs(Wg);
 bs:=List(pc,w->PreImagesRepresentative(phi,w));
 return List(bs,w->List(ExponentsOfPcElement(pc,Image(phi,w^g*w^-1)),x->x*Z(2)));
end;;


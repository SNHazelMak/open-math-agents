H4Restrict:=function(e,U,map)
 local a,b,i,j,r,lhs,rhs,coords,T,hom,A;
 a:=Pcgs(U); b:=List(a,x->PreImagesRepresentative(e.onto,Image(map,x)));
 T:=[];
 for i in [1..Length(a)] do
  for j in [1..i] do
   if i=j then
    lhs:=b[i]^RelativeOrders(a)[i]; rhs:=a[i]^RelativeOrders(a)[i];
   else
    lhs:=b[i]^b[j]; rhs:=a[i]^a[j];
   fi;
   r:=lhs/MappedPcElement(rhs,a,b);
   Assert(0,r in e.A);
   Add(T,ExponentsOfPcElement(Pcgs(e.E),r){[Length(Pcgs(e.P))+1..Length(Pcgs(e.E))]}*Z(2));
  od;
 od;
 hom:=TwoCohomology(U,H4Module(U,1)).cohom;
 A:=TransposedMat(T);
 Assert(0,ForAll(A,v->v in Source(hom)));
 return List(A,v->Image(hom,v));
end;;

SizeScreen([4000,24]);; LoadPackage("smallgrp");;
# m(GX) via the closure of element centralizers under intersection
MCD:=function(GX)
 local cs,lat,c,new,a,m;
 cs:=Set(List(ConjugacyClasses(GX),cl->Centralizer(GX,Representative(cl))));
 cs:=Set(Concatenation(List(cs,C->ConjugateSubgroups(GX,C))));
 lat:=[GX]; 
 for c in cs do
  new:=[];
  for a in lat do Add(new,Intersection(a,c)); od;
  lat:=Set(Concatenation(lat,new));
 od;
 return Maximum(List(lat,A->Size(A)*Size(Centralizer(GX,A))));
end;;
cnt:=0;; bad:=0;; jord:=[];;
for n in [32,64,128] do
 for i in [1..NrSmallGroups(n)] do
  if n=128 and i mod 7<>0 then continue; fi;
  GX:=SmallGroup(n,i);
  if IsAbelian(GX) then continue; fi;
  Ds:=Filtered(NormalSubgroups(GX),D->Index(GX,D)=4 and IsCyclic(GX/D));
  if Ds=[] then continue; fi;
  m:=fail;
  for D in Ds do
   S:=Centre(D);
   if Centralizer(GX,D)<>S or not IsElementaryAbelian(S) then continue; fi;
   if m=fail then m:=MCD(GX); fi;
   if Size(D)*Size(S)<>m or Size(GX)*Size(Centre(GX))<>m then continue; fi;
   cnt:=cnt+1;
   hom:=NaturalHomomorphismByNormalSubgroup(GX,D);
   t:=PreImagesRepresentative(hom,MinimalGeneratingSet(Image(hom))[1]);
   N2:=ClosureGroup(D,t^2);
   if Size(N2)*Size(Centralizer(GX,N2))<>m then bad:=bad+1; Print("BAD ",[n,i],"\n"); fi;
   AddSet(jord,[Size(S)/Size(Centralizer(S,t)),Size(S)/Size(Centralizer(S,t^2))]);
  od;
 od;
 Print("order ",n," configs so far ",cnt," bad ",bad," indices ",jord,"\n");
od;
QUIT;


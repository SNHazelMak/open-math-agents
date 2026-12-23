SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cand_1.g"); P:=Candidate();;
RCDtop:=function(X)
 local els,cs,lat,c,seen,best,A,w,full;
 els:=AsSSortedList(X); full:=BlistList(els,els);
 cs:=Set(els,x->BlistList(els,AsList(Centralizer(X,x))));
 lat:=[full];
 for c in cs do
  seen:=ShallowCopy(lat);
  for seen in seen do
   A:=IntersectionBlist(seen,c);
   if not A in lat then Add(lat,A); fi;
  od;
 od;
 best:=0;
 for c in lat do
  A:=Subgroup(X,ListBlist(els,c)); w:=Size(A)*Size(Centralizer(X,A));
  if w>best then best:=w; fi;
 od;
 Print("X=",Size(X)," types=",Length(cs)," lattice=",Length(lat)," best=",best,
       " full=",Size(X)*Size(Centre(X))," top=",best=Size(X)*Size(Centre(X)),"\n");
 return best=Size(X)*Size(Centre(X));
end;;
Ptop:=RCDtop(P);
QUIT;

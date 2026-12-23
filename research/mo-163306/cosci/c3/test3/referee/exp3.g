SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
scan:=function(size)
 local id,g,ab,l3,bad,n,ex;
 bad:=[]; n:=0;
 for id in [1..NumberSmallGroups(size)] do
  g:=SmallGroup(size,id);
  if NilpotencyClassOfGroup(g)<>3 then continue; fi;
  ab:=AbelianInvariants(g);
  if Length(ab)<3 or Length(ab)>5 or Number(ab,z->z=4)<>1 or Maximum(ab)>4 then continue; fi;
  n:=n+1;
  l3:=LowerCentralSeries(g)[3];
  ex:=Exponent(l3);
  if ex>2 or Exponent(DerivedSubgroup(g))>4 or not IsSubset(Centre(g),Agemo(g,2,2)) then
   Add(bad,[id,ab,ex,Exponent(DerivedSubgroup(g)),IsSubset(Centre(g),Agemo(g,2,2))]);
  fi;
 od;
 Print("order ",size," matched ",n," failures ",bad,"\n");
end;;
scan(64); scan(128); scan(256);
QUIT;

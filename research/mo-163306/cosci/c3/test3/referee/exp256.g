SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
ids:=IdsOfAllSmallGroups(Size,256,NilpotencyClassOfGroup,3,IsAbelian,false);;
Print("class3 ",Length(ids),"\n");
bad:=0; n:=0;
for id in ids do
 g:=SmallGroup(256,id);
 ab:=AbelianInvariants(g);
 if Length(ab)<3 or Length(ab)>5 or Number(ab,z->z=4)<>1 or Maximum(ab)>4 then continue; fi;
 n:=n+1;
 if Exponent(LowerCentralSeries(g)[3])>2 or Exponent(DerivedSubgroup(g))>4 or not IsSubset(Centre(g),Agemo(g,2,2)) then
  bad:=bad+1; Print("fail ",id," ",ab," exp3 ",Exponent(LowerCentralSeries(g)[3]),"\n");
 fi;
od;
Print("matched ",n," bad ",bad,"\n");
QUIT;

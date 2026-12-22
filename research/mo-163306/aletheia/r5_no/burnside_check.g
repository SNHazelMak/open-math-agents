SizeScreen([4000,24]);; LoadPackage("smallgrp");;
for n in [64,128] do
  bad:=Filtered([1..NrSmallGroups(n)],function(i) local d; d:=DerivedSubgroup(SmallGroup(n,i)); return Size(d)=8 and not IsAbelian(d); end);
  Print("n=",n," nonabelian derived of order 8: ",bad,"\n");
od;
QUIT;

SizeScreen([4000,24]);; LoadPackage("smallgrp");; start9:=Runtime();; cap9:=380000;;
for i in [1621,53064,53089] do if Runtime()-start9>cap9 then break; fi; if i=1621 then D:=SmallGroup(128,i); else D:=SmallGroup(256,i); fi; Print("BASE ",i," ",StructureDescription(D)," ",AbelianInvariants(Centre(D))," ",AbelianInvariants(FrattiniSubgroup(D))," ",List(LowerCentralSeries(D),Size),"\n"); od; Print("VISITED 3 ",Runtime()-start9,"\n");
QUIT;

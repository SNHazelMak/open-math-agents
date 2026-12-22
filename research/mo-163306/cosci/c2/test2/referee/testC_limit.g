SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
B1:=X->Omega(Centre(X),2,1);;
P:=SmallGroup(128,696);; R:=B1(P);;
XX:=Filtered(NormalSubgroups(P),x->Size(x)=32 and IdGroup(x)=[32,22]);;
Print("SG(128,696): |R|=",Size(R)," #normal SG(32,22)=",Length(XX)," quotient ids by R ",List(XX,x->IdGroup(x/R))," contain R ",List(XX,x->IsSubset(x,R)),"\n");
QUIT;

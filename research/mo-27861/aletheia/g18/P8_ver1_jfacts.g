LoadPackage("polycyclic");;
for id in [[32,46],[32,47],[64,193],[64,194],[64,195]] do
  J:=SmallGroup(id[1],id[2]);
  cz:=Centre(J); O:=Omega(cz,2,1); F:=FrattiniSubgroup(J);
  Print(id," V=",AbelianInvariants(J)," Z=",AbelianInvariants(cz)," M=",AbelianInvariantsMultiplier(J),
    " |J'|=",Size(DerivedSubgroup(J))," d=",Length(AbelianInvariants(J))," PhiInOmega=",IsSubgroup(O,F),
    " |Omega1Z|=",Size(O)," rankZ=",Length(AbelianInvariants(cz)),"\n");
od;
# 8 ties: check P8 claims on I
for i in [170..178] do
  I:=SmallGroup(128,i);
  Print("I ",i," W=",AbelianInvariants(I)," C=",AbelianInvariants(Centre(I))," M=",AbelianInvariantsMultiplier(I),"\n");
od;
QUIT;



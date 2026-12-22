P:=SmallGroup(512,2014);;
z:=First(Elements(Centre(P)),x->Order(x)=64);;
Q:=P/Subgroup(P,[z^32]);;
Print("Q ",IdGroup(Q)," Z ",AbelianInvariants(Centre(Q))," CL ",NilpotencyClassOfGroup(Q)," ab ",AbelianInvariants(Q/DerivedSubgroup(Q)),"\n");;
QUIT_GAP(0);;

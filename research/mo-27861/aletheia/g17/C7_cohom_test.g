LoadPackage("cohomolo");;
for i in [67,133,154] do
 Q:=PcGroupToPcpGroup(SmallGroup(128,i));
 C:=CRRecordByMats(Q,List(Igs(Q),x->IdentityMat(1,GF(2))));
 cc:=TwoCohomologyCR(C);
 Print("Q ",i," rels ",cc.factor.rels," nr ",Product(cc.factor.rels),"\n");
 L:=ExtensionClassesCR(C);
 Print("EXT ",Length(L)," sample ",L[1],"\n");
 Print("SAMPLE TYPE ",Size(L[1])," CL ",NilpotencyClassOfGroup(L[1]),"\n");
od;
QUIT_GAP(0);;

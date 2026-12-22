LoadPackage("hap");;
LoadPackage("cohomolo");;
for s in ["Cocycle","Extension","Cohomology","Homology","Resolution","Cover"] do
 Print(s, " ", Filtered(NamesGVars(),x->PositionSublist(LowercaseString(x),LowercaseString(s))<>fail),"\n");
od;
Print("OP Extension ",Extension,"\n");
Print("OP TwoCohomologyTrivialModule ",TwoCohomologyTrivialModule,"\n");
Print("OP ExtensionClassesCR ",ExtensionClassesCR,"\n");
Print("OP Extensions ",Extensions,"\n");
Print("PCP ",Filtered(NamesGVars(),x->PositionSublist(x,"PcpGroup")<>fail),"\n");
QUIT_GAP(0);;

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");
ScreenSelfTest();
SizeScreen([150,100]);
LCK:=WreathProduct(SymmetricGroup(4),Group((1,2)));
LCD:=Last(LowerCentralSeries(LCK));
LCQ:=LCK/LCD;
if Size(LCK)<>1152 or not IsTrivial(Centre(LCK)) or
   Size(LCD)<>144 or SafeId(LCQ)<>[8,3] or
   IsomorphismGroups(LCD,DirectProduct(AlternatingGroup(4),AlternatingGroup(4)))=fail then Error("base"); fi;
LCA:=AutomorphismGroup(Image(IsomorphismPcGroup(LCK)));
if Size(LCA)<>Size(LCK) then Error("not complete"); fi;
Print("[K,residual,quotient,Aut K] = ",[Size(LCK),Size(LCD),SafeId(LCQ),Size(LCA)],"\n");

# Inflate the cyclic action from the first check directly to K.
# Its outgoing edge can be computed independently using Aut(G).
LCh:=NaturalHomomorphismByNormalSubgroup(LCK,LCD);
LCT:=CyclicGroup(4);
LCB:=AutomorphismGroup(LCT);
LCq:=Image(LCh);
LCm:=First(NormalSubgroups(LCq),U->Index(LCq,U)=2);
LCrho:=NaturalHomomorphismByNormalSubgroup(LCq,LCm);
LCact:=LCh*LCrho*IsomorphismGroups(Image(LCrho),LCB);
LCG:=SemidirectProduct(LCK,LCact,LCT);
LCG:=Image(IsomorphismPcGroup(LCG));
LCres:=Last(LowerCentralSeries(LCG));
# GAP returns the upper central series in descending order.
LCZ:=First(UpperCentralSeries(LCG));
LCP:=LCG/LCres;
if Size(LCres)<>144 or Size(LCZ)<>4 or Size(LCP)<>32 or
   Size(Centre(LCG))<>2 then Error("not the expected nondirect cover"); fi;
LCAut:=AutSucc(LCG);
if Size(LCAut)<>1152*16 then Error("inflated edge"); fi;
LCY:=LCAut/Last(LowerCentralSeries(LCAut));
if Size(LCY)<>128 then Error("successor cover"); fi;
Print("[G,Z(G),hypercentre,P,Aut G,Y] = ",[Size(LCG),Size(Centre(LCG)),Size(LCZ),SafeId(LCP),Size(LCAut),SafeId(LCY)],"\n");
Print("Lnc CHECK2 PASS\n");
QUIT_GAP(0);

LoadPackage("autpgrp");;
P:=SmallGroup(512,2014);;
Print("ID ",IdGroup(P)," code ",CodePcGroup(P),"\n");;
Print("SIZE ",Size(P)," CL ",NilpotencyClassOfGroup(P),"\n");;
Print("Z ",StructureDescription(Centre(P))," Zinv ",AbelianInvariants(Centre(P)),"\n");;
Print("QI ",IdGroup(P/Centre(P))," ",StructureDescription(P/Centre(P)),"\n");;
Print("DER ",StructureDescription(DerivedSubgroup(P)),"\n");;
Print("AB ",AbelianInvariants(P/DerivedSubgroup(P))," MIN ",RankPGroup(P),"\n");;
A:=AutomorphismGroup(P);;
Print("AUTSIZE ",Size(A)," OUT ",Size(A)/Size(P/Centre(P))," AUTSOL ",IsSolvableGroup(A),"\n");;
H:=Image(IsomorphismPcGroup(A));;
Print("H CL ",NilpotencyClassOfGroup(H)," Z ",AbelianInvariants(Centre(H))," DER ",StructureDescription(DerivedSubgroup(H))," AB ",AbelianInvariants(H/DerivedSubgroup(H)),"\n");;
Print("HISOP ",IsomorphismGroups(H,P)<>fail," code ",CodePcGroup(H),"\n");;
Print("H2SIZE ",Size(AutomorphismGroup(H)),"\n");;
pcs:=SpecialPcgs(P);;
Print("PCGSRELORD ",RelativeOrders(pcs),"\n");;
for x in Elements(Centre(P)) do
  if Order(x)=Exponent(Centre(P)) then
    Print("ZGEN ",ExponentsOfPcElement(pcs,x),"\n");
    break;
  fi;
od;
for i in [1..Length(pcs)] do
  e:=RelativeOrders(pcs)[i];;
  Print("POWER ",i,"^",e," = ",ExponentsOfPcElement(pcs, pcs[i]^e),"\n");
  for j in [i+1..Length(pcs)] do
    Print("COMM ",i,",",j," = ",ExponentsOfPcElement(pcs, Comm(pcs[i],pcs[j])),"\n");
  od;
od;
z:=Elements(Centre(P));;
z2:=Filtered(z,x->Order(x)=2);;
Print("Z2 ",Length(z2),"\n");;
for x in z2 do
  Q:=P/Subgroup(P,[x]);;
  Print("Q2 ",IdGroup(Q)," ",StructureDescription(Q)," code ",CodePcGroup(Q),"\n");
od;
z4:=Filtered(z,x->Order(x)=4);;
for x in z4 do
  if x^2=z2[1] then
    Q:=P/Subgroup(P,[x]);;
    Print("Q4 ",IdGroup(Q)," ",StructureDescription(Q),"\n");
  fi;
od;
QUIT_GAP(0);;

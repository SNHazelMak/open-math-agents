SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("cosci/c5L8/test1/cand_512.g");;
r:=Control512();; P:=r[1];; M:=r[2];; N:=r[3];;
rws:=FamilyObj(One(P))!.rewritingSystem;;
Print("confluent ",IsConfluent(rws),"\n");
# independent cross-check: rebuild via permutation representation
pr:=IsomorphismPermGroup(P);; Print("perm size ",Size(Image(pr)),"\n");
Print("|P| ",Size(P)," normal ",IsNormal(P,M)," ",IsNormal(P,N)," P/M ",AbelianInvariants(P/M)," P/N ",AbelianInvariants(P/N)," MN=P ",ClosureGroup(M,N)=P,"\n");
D:=Intersection(M,N);; h:=NaturalHomomorphismByNormalSubgroup(P,D);; Q:=Image(h);;
XX:=List(Filtered(NormalSubgroups(Q),XX->Size(XX)=4 and AbelianInvariants(Q/XX)=[2,2] and Size(Intersection(XX,Image(h,M)))=1),XX->PreImage(h,XX));;
Print("|P:D| ",Index(P,D)," #frame ",Length(XX)," N in ",N in XX,"\n");
C:=Filtered(XX,XX->XX<>N);;
Print("M~N ",IsomorphismGroups(M,N)<>fail," IdGroup M,N ",IdGroup(M),IdGroup(N),"\n");
Print("C ids ",List(C,IdGroup)," M~C ",List(C,c->IsomorphismGroups(M,c)<>fail),"\n");
G:=List(C,c->ClosureGroup(N,c));;
Print("G ids ",List(G,IdGroup),"\n");
Print("rank P ",Length(AbelianInvariants(P)),"\n");
QUIT;

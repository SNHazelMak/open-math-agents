# N1 check 4: for the two centreless K of order <= 120 whose Q = K/gamma_inf(K) has a nonabelian Sylow
# subgroup, compute the image I_K of Aut(K) in Aut(Q).  Theorem (c) requires Lambda cap I_K = Inn(Q).
Print("GAP ",GAPInfo.Version,"\n");
for kid in [[72,40],[72,41]] do
  K:=SmallGroup(kid[1],kid[2]);
  A:=AutomorphismGroup(K);
  D:=LowerCentralSeries(K); D:=D[Length(D)];
  hom:=NaturalHomomorphismByNormalSubgroup(K,D); Q:=ImagesSource(hom);
  AQ:=AutomorphismGroup(Q);
  imgs:=List(GeneratorsOfGroup(A),a->GroupHomomorphismByImages(Q,Q,GeneratorsOfGroup(Q),
          List(GeneratorsOfGroup(Q),q->Image(hom,Image(a,PreImagesRepresentative(hom,q))))));
  IK:=Subgroup(AQ,imgs);
  InnQ:=InnerAutomorphismsAutomorphismGroup(AQ);
  Print("K=",kid," ",StructureDescription(K)," |Out K|=",Size(A)/Size(K),
        " Out K=",StructureDescription(A/InnerAutomorphismsAutomorphismGroup(A)),
        " Q=",IdGroup(Q)," |Aut Q|=",Size(AQ)," |I_K|=",Size(IK)," |Inn Q|=",Size(InnQ),
        " I_K=Aut Q: ",Size(IK)=Size(AQ),"\n");
od;
Print("DONE\n");
QUIT;

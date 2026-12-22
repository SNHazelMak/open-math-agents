LoadPackage("polycyclic");;
LoadPackage("cohomolo");;
LoadPackage("autpgrp");;

C7DescOne := function(n,ids)
  local i,Q,C,L,j,E,P,asize,cl,z,code,hits,nreps,seen;
  hits:=[]; nreps:=0; seen:=[];
  for i in ids do
    Q:=PcGroupToPcpGroup(SmallGroup(n,i));
    C:=CRRecordByMats(Q,List(Igs(Q),x->IdentityMat(1,GF(2))));
    L:=ExtensionClassesCR(C);
    Print("PARENT ",n," ",i," EXT ",Length(L),"\n");
    for j in [1..Length(L)] do
      E:=L[j]; P:=PcpGroupToPcGroup(E);
      code:=CodePcGroup(P);
      nreps:=nreps+1;
      if code in seen then continue; fi;
      Add(seen,code);
      cl:=NilpotencyClassOfGroup(P); z:=Centre(P);
      asize:=AutomorphismGroupPGroup(P).size;
      if asize=Size(P) then
        Add(hits,[n,i,j,code,cl,AbelianInvariants(z),AbelianInvariants(P/DerivedSubgroup(P))]);
        Print("HIT ",Last(hits),"\n");
      fi;
    od;
    Print("DONEPARENT ",n," ",i," reps ",nreps," unique-codes ",Length(seen),"\n");
  od;
  Print("SUMMARY n=",n," parents=",Length(ids)," reps=",nreps," unique=",Length(seen),
        " hits=",Length(hits),"\n");
  Print("HITS ",hits,"\n");
  return hits;
end;;

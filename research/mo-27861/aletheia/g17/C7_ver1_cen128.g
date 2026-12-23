LoadPackage("autpgrp");; LoadPackage("polycyclic");; LoadPackage("cohomolo");;
ids:=[];
for i in [1..NumberSmallGroups(128)] do
  P:=SmallGroup(128,i); cenz:=Centre(P);
  if IsCyclic(cenz) and Size(cenz)>=8 and NilpotencyClassOfGroup(P)>=3 then Add(ids,i); fi;
od;
Print("SRC128 ",ids,"\n");
tot:=0; hits:=0; idl:=[];
for i in ids do
  Q:=SmallGroup(128,i);
  dimH2:=Length(AbelianInvariants(Q))+Length(Filtered(AbelianInvariantsMultiplier(Q),x->x>1));
  C:=CRRecordByMats(PcGroupToPcpGroup(Q),List(Igs(PcGroupToPcpGroup(Q)),x->IdentityMat(1,GF(2))));
  L:=ExtensionClassesCR(C);
  Print("Q ",i," |H2|=",2^dimH2," ext=",Length(L),"\n");
  for ext in L do
    P:=PcpGroupToPcGroup(ext); tot:=tot+1;
    id:=IdGroup(P); Add(idl,id[2]);
    s:=Size(AutomorphismGroup(SmallGroup(id)));
    if s=256 then hits:=hits+1; Print("HIT ",i," ",id,"\n"); fi;
  od;
od;
Print("TOTAL ",tot," distinctIds ",Length(Set(idl))," hits ",hits,"\n");
QUIT_GAP(0);;

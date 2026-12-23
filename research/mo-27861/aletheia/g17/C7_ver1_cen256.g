LoadPackage("autpgrp");; LoadPackage("polycyclic");; LoadPackage("cohomolo");;
ids:=[150,168,169,195,196,324,325,352,353,369,370,375,444,447,450,457,501,502,532,4471,4473,4590,4592,4990,4999,5034,5035,5585,5601,5605,5611,5621,5634,5655,5656,5672,5673,5780,5873,5890,5903,5904,5906,5967,5969,5970,5975,6111,6114,6117,6152,6185,6186,6187,6188,6258,6544,6546,6618,6630,6631,6635,6636,6643,13775,14465,14471,14546,16782,16821,26328,26389,26416,26429,26430,26431,26451,53171];;
bad:=0; tot:=0;
for i in ids do
  Q:=SmallGroup(256,i); cenz:=Centre(Q);
  if not (IsCyclic(cenz) and Size(cenz)>=8 and NilpotencyClassOfGroup(Q)>=3) then Print("NOTSRC ",i,"\n"); fi;
  d:=Length(AbelianInvariants(Q))+Length(Filtered(AbelianInvariantsMultiplier(Q),x->x>1));
  tot:=tot+2^d;
  Print("Q ",i," |H2|=",2^d,"\n");
od;
Print("SUMH2 ",tot,"\n");
# random spot-check of extension Aut orders for a few 256-sources, via IdGroup-free route (perm Aut)
for i in [150,5585,26416] do
  Q:=PcGroupToPcpGroup(SmallGroup(256,i));
  L:=ExtensionClassesCR(CRRecordByMats(Q,List(Igs(Q),x->IdentityMat(1,GF(2)))));
  m:=0;
  for ext in L{[1..Minimum(16,Length(L))]} do
    P:=PcpGroupToPcGroup(ext); s:=Size(AutomorphismGroup(P));
    if s=512 then Print("HIT256 ",i,"\n"); fi; m:=Maximum(m,0);
  od;
  Print("SPOT ",i," ext=",Length(L)," checked ",Minimum(16,Length(L)),"\n");
od;
QUIT_GAP(0);;

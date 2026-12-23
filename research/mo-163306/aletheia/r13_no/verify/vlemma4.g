SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
# Lemma 4 screen: every 2-group M (orders 32..256) whose derived subgroup H is nonabelian of
# order 16 with d(H)>=3: H must be SG(16,11) or SG(16,12), |image of M in Aut(H)|=32,
# Z(H) <= [H,M], |Z(H)|=4.
start:=Runtime();; found:=[];; fails:=0;;
for n in [32,64,128,256] do
  for i in [1..NrSmallGroups(n)] do
    if Runtime()-start>480000 then break; fi;
    M:=SmallGroup(n,i);
    H:=DerivedSubgroup(M);
    if Size(H)<>16 or IsAbelian(H) or RankPGroup(H)<3 then continue; fi;
    id:=IdGroup(H)[2];
    gens:=GeneratorsOfGroup(M);
    img:=Group(List(gens,m->ConjugatorAutomorphism(H,m)),IdentityMapping(H));
    cHM:=CommutatorSubgroup(H,M);
    ok:= id in [11,12] and Size(img)=32 and IsSubgroup(cHM,Center(H)) and Size(Center(H))=4;
    if not ok then fails:=fails+1; Print("FAIL ",[n,i],"  H=",id," |B|=",Size(img),"\n"); fi;
    Add(found,[n,i,id]);
  od;
  Print("order ",n," cumulative found=",Length(found)," fails=",fails," ms=",Runtime()-start,"\n");
od;
Print("ids seen ",Collected(List(found,x->x[3])),"\n");
Print("DONE vlemma4\n");
QUIT;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
Read("aletheia/r8_yes/build.g");;
Read("cosci/c2/reflect/h11build.g");;
Rep:=function(tag,r)
 local P,M,N,G,iM,iN,iG,mg;
 if r=fail or IsString(r[1]) then Print(tag," construction fail ",r,"\n"); return; fi;
 P:=r[1];M:=r[2];N:=r[3];
 G:=Filtered(MaximalSubgroups(P),X->IsSubset(X,N));
 iM:=EvInv(M); iN:=EvInv(N); iG:=List(G,EvInv);
 mg:=(EvMatch(iG[1],iG[2])+EvMatch(iG[1],iG[3])+EvMatch(iG[2],iG[3]))/3;
 Print(tag," |P| ",Size(P)," D ok ",r[5]," class M N ",NilpotencyClassOfGroup(M)," ",NilpotencyClassOfGroup(N),
  " PhiAb rank M N ",Length(AbelianInvariants(FrattiniSubgroup(M)))," ",Length(AbelianInvariants(FrattiniSubgroup(N))),
  " MNmatch ",EvMatch(iM,iN)," Gmatch ",mg," score(marking) ",Float(10+45*EvMatch(iM,iN)+45*mg),
  " failing MN comps ",Filtered([1..14],i->iM[i]<>iN[i]),"\n");
end;;
cnt:=0;;
for L in [[128,1621,[[65,52,21,24],[114,17,59,26],[2,47,97,23],6]],[256,53064,[[250,21,25,29,6],[116,20,27,88,6],[2,138,76,27,6],36]]] do
 ks:=KList(L[1],L[2],L[3]);
 Print("leader ",L[2]," fixed central involutions k in D: ",Length(ks),"\n");
 Rep(Concatenation("H11ext ",String(L[2])),BuildQ8(L[1],L[2],L[3],0,"ext")); cnt:=cnt+1;
 for kk in ks do
  Rep(Concatenation("H11id ",String(L[2])," k=",String(kk)),BuildQ8(L[1],L[2],L[3],kk,"id")); cnt:=cnt+1;
 od;
od;
Print("H11 constructions visited ",cnt,"\n");
QUIT;

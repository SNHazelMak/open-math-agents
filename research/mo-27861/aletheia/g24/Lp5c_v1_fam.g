Read("Lp5c_v1_lib.g");;
# Family P(k,D): exact a(A) = k, and escape a(Aut A) >= k+2 (witness).
Fam:=function(k,D,e,second)
  local P,a,A,aA,B;
  P:=VCover(k,D,e);
  a:=VRank(P);
  A:=AutSucc(P);
  Print("FAM ",[k,D,e]," P=",VData(P,a)," Z=",AbelianInvariants(Centre(P))," |A|=",Size(A)," pgrp=",IsPGroup(A),"\n");
  aA:=VRank(A);
  Print("  A=",VData(A,aA)," Z(A)=",AbelianInvariants(Centre(A)),"\n");
  if second and IsPGroup(A) then
    B:=AutSucc(A);
    if IsPGroup(B) then Print("  |AutA|=",Size(B)," a(AutA)>=",VGreedy(B,20),"\n"); else Print("  AutA not p-group |B|=",Size(B),"\n"); fi;
  fi;
end;;
Fam(5,16,1,false);
Fam(6,16,1,false);
Fam(5,32,1,false);
Fam(3,8,1,true);
Fam(4,8,1,true);
Fam(3,16,1,true);
Fam(7,8,1,false);
Fam(7,8,0,false);
Print("DONE\n");

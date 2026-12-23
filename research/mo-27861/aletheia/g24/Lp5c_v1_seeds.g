Read("Lp5c_v1_lib.g");;
# Seeds: membership in E_2 and second-step escape; constructions vs. SmallGroups.
VSeed:=function(P,name)
  local a,A,aA,B,gB,S,F;
  a:=VRank(P);
  S:=Omega(Centre(P),2,1); F:=FrattiniSubgroup(P);
  A:=AutSucc(P);
  Print("SEED ",name," P=",VData(P,a)," S<=Phi=",IsSubgroup(F,S)," |A|=",Size(A)," pgrp=",IsPGroup(A),"\n");
  aA:=VRank(A);
  Print("  A=",VData(A,aA),"\n");
  if aA=a and Size(A)<=2^13 then
    B:=AutSucc(A);
    gB:=VGreedy(B,20);
    Print("  |AutA|=",Size(B)," pgrp=",IsPGroup(B)," a(AutA)>=",gB," d=",RankPGroup(B),"\n");
  fi;
end;;
VSeed(SmallGroup(256,328),"256.328");
VSeed(SmallGroup(256,330),"256.330");
VSeed(SmallGroup(512,871),"512.871");
VSeed(SmallGroup(512,1714),"512.1714");
Print("ISO P(5,8,1)~ ",IdGroup(VCover(5,8,1))," P(5,8,0)~ ",IdGroup(VCover(5,8,0)),"\n");
Print("ISO P(5,16,1)~512.871: ",IsomorphismGroups(VCover(5,16,1),SmallGroup(512,871))<>fail,"\n");
Print("ISO P(6,8,1)~512.1714: ",IsomorphismGroups(VCover(6,8,1),SmallGroup(512,1714))<>fail,"\n");
Print("DONE\n");

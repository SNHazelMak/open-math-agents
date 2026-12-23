Read("Lp5b_ver1_edges.g");;
BruteRank:=function(G,p) local best,E; best:=0;
  for E in Filtered(List(ConjugacyClassesSubgroups(G),Representative),H->IsElementaryAbelian(H) and IsPGroup(H) and PrimePGroup(H)=p) do best:=Maximum(best,Length(Factors(Size(E)))); od; return best; end;;
for n in [8,16] do for i in [1..NrSmallGroups(n)] do P:=SmallGroup(n,i); if IsAbelian(P) then continue; fi;
  Y:=Image(IsomorphismPcGroup(SylowSubgroup(AutSucc(P),2)));
  Print([n,i]," a=",VRank(P,2,infinity)," brute=",BruteRank(P,2)," aA=",VRank(Y,2,infinity)," bruteA=",BruteRank(Y,2),"\n"); od; od;
QUIT;

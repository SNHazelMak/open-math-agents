Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/g20/Lnc_ver1_lib.g");
VActs := function(Q, N, depth, cap, maxh)
  local A, Afix, homs, hom, P, iP, S, U, cnt, gZ;
  A:=AutomorphismGroup(N);
  gZ:=GeneratorsOfGroup(Centre(N));
  Afix:=SubgroupProperty(Image(IsomorphismPermGroup(A)), x->true);
  Afix:=Stabilizer(A, gZ, OnTuples);
  homs:=AllHomomorphismClasses(Q, Afix);
  homs:=Filtered(homs, h->IsSubgroup(Kernel(h),Centre(Q)) and not IsSubgroup(Kernel(h),Q));
  cnt:=0;
  for hom in homs do
    cnt:=cnt+1; if cnt>maxh then break; fi;
    P:=SemidirectProduct(Q,hom,N); iP:=IsomorphismPcGroup(P);
    S:=Image(Embedding(P,1)*iP); U:=Image(Embedding(P,2)*iP);
    VChain(Image(iP),U,S,Concatenation(String(IdGroup(Q)),"<-",String(IdGroup(N)),"#",String(cnt)),depth,cap);
  od;
end;
for Qid in [[8,3],[8,4]] do
  for n in [8,16,32] do
    for i in [1..NrSmallGroups(n)] do
      N:=SmallGroup(n,i);
      if Exponent(Centre(N))>=4 or (n<=16 and not IsAbelian(N)) then
        VActs(SmallGroup(Qid[1],Qid[2]),N,1,4096,6);
      fi;
    od;
  od;
  Print("after Q=",Qid," ",VStats,"\n");
od;
for Qid in [[27,3],[27,4]] do
  for n in [9,27,81] do
    for i in [1..NrSmallGroups(n)] do
      N:=SmallGroup(n,i);
      if Exponent(Centre(N))>=9 or (n=27 and not IsAbelian(N)) then
        VActs(SmallGroup(Qid[1],Qid[2]),N,1,19683,4);
      fi;
    od;
  od;
  Print("after Q=",Qid," ",VStats,"\n");
od;
Print("FINAL ",VStats,"\n");
QUIT_GAP(0);

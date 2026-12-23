Read("Lp5c_check.g");;
Root5:=function(N)
  local F,g,C,i,P,Y,B,Z,j,w;
  F:=FreeGroup(IsSyllableWordsFamily,N+1);
  g:=GeneratorsOfGroup(F);
  C:=SingleCollector(F,Concatenation([2*N],List([1..N],i->2)));
  SetPower(C,1,g[N+1]);
  for i in [2..N] do SetConjugate(C,i,1,g[i]*g[i+1]); od;
  P:=RefinedPcGroup(GroupByRws(C));
  if Size(P)<>N*2^(N+1) or NilpotencyClassOfGroup(P)<>N or AbelianInvariants(Centre(P))<>[4] then ScreenFail("cover"); fi;
  Print("COVER ",N," ",Data5(P,N)," Z=",AbelianInvariants(Centre(P)),"\n");
  Y:=AutSucc(P);
  if Size(Y)<>2^(2*N-1)*N or not IsPGroup(Y) then ScreenFail("Aut cover"); fi;
  Print("FIRST ",N," ",Data5(Y,N)," (rank by theorem) Z=",AbelianInvariants(Centre(Y)),"\n");
  if RankPGroup(Y)<4 or AbelianInvariants(Centre(Y))<>[4] then ScreenFail("generators/centre"); fi;
  if N=8 then
    g:=Pcgs(Y); w:=u->ExponentsOfPcElement(g,u)*List([0..Length(g)-1],i->2^i);
    B:=[];
    for i in [1..Length(g)] do
      for j in [1..i-1] do Add(B,w(Comm(g[i],g[j]))); od;
      Add(B,w(g[i]^2));
    od;
    Print("TABLE ",[Size(P),0,Length(g)]," ",B,"\n");
    B:=AutomorphismGroup(Y);
    Print("SECOND ",N," |B|=",Size(B)," factors=",Collected(FactorsInt(Size(B))),"\n");
    if IsPGroup(B) then
      Z:=Image(IsomorphismPcGroup(B));
      if not Greedy5(Z,2,N+2,15) then ScreenFail("cover rank witness"); fi;
      Print("SECOND DATA ",Data5(Z,N+2)," (rank lower bound) Z=",AbelianInvariants(Centre(Z)),"\n");
    fi;
  fi;
end;;
Root5(8);
ScreenPass();

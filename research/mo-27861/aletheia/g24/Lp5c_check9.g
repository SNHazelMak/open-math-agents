Read("Lp5c_check.g");;
Wreath5:=function(N)
  local F,g,C,i,P,Y,B,Z,j,w;
  F:=FreeGroup(IsSyllableWordsFamily,N+1);
  g:=GeneratorsOfGroup(F);
  C:=SingleCollector(F,Concatenation([N],List([1..N],i->2)));
  for i in [2..N] do SetConjugate(C,i,1,g[i]*g[i+1]); od;
  P:=RefinedPcGroup(GroupByRws(C));
  if Size(P)<>N*2^N or NilpotencyClassOfGroup(P)<>N or Size(Centre(P))<>2 then ScreenFail("wreath"); fi;
  Print("WREATH ",N," ",Data5(P,N),"\n");
  Y:=AutSucc(P);
  if Size(Y)<>2^(2*N-2)*N/2 or not IsPGroup(Y) then ScreenFail("Aut wreath"); fi;
  Print("FIRST ",N," ",Data5(Y,N)," (rank by theorem) Z=",AbelianInvariants(Centre(Y)),"\n");
  if RankPGroup(Y)<4 then ScreenFail("generator bound"); fi;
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
      if not Greedy5(Z,2,N+1,15) then ScreenFail("wreath rank witness"); fi;
      Print("SECOND DATA ",Data5(Z,N+1)," (rank lower bound)\n");
    fi;
  fi;
end;;
for n5 in [8,16] do Wreath5(n5); od;
ScreenPass();

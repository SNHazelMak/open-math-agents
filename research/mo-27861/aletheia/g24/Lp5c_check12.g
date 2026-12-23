Read("Lp5c_check.g");;
Trial12:=function(k,D)
  local N,F,g,C,i,P,Y,B,Z,j,w,iso;
  N:=2^LogInt(2*k-1,2);
  F:=FreeGroup(IsSyllableWordsFamily,k+1);
  g:=GeneratorsOfGroup(F);
  C:=SingleCollector(F,Concatenation([D],List([1..k],i->2)));
  SetPower(C,1,g[k+1]);
  for i in [2..k] do SetConjugate(C,i,1,g[i]*g[i+1]); od;
  P:=RefinedPcGroup(GroupByRws(C));
  if Size(P)<>D*2^k or NilpotencyClassOfGroup(P)<>k or AbelianInvariants(Centre(P))<>[2*D/N] then ScreenFail("cover"); fi;
  Print("COVER ",[k,D]," ",Data5(P,k)," Z=",AbelianInvariants(Centre(P)),"\n");
  if k=5 and D=16 then
    iso:=IsomorphismGroups(P,SmallGroup(512,871));
    if iso=fail or not IsBijective(iso) then ScreenFail("seed"); fi;
    Print("SEED ISOMORPHISM ",List(GeneratorsOfGroup(P),g->Image(iso,g)),"\n");
  fi;
  Y:=AutSucc(P);
  if Size(Y)<>2^(2*k-2)*D or not IsPGroup(Y) then ScreenFail("Aut cover"); fi;
  Print("FIRST ",[k,D]," ",Data5(Y,k)," (rank by theorem) Z=",AbelianInvariants(Centre(Y)),"\n");
  if RankPGroup(Y)<4 or AbelianInvariants(Centre(Y))<>[2*D/N] then ScreenFail("generators/centre"); fi;
  if Size(Y)<=2^20 then
    g:=Pcgs(Y); w:=u->ExponentsOfPcElement(g,u)*List([0..Length(g)-1],i->2^i);
    B:=[];
    for i in [1..Length(g)] do
      for j in [1..i-1] do Add(B,w(Comm(g[i],g[j]))); od;
      Add(B,w(g[i]^2));
    od;
    Print("TABLE ",[Size(P),k,Length(g)]," ",B,"\n");
  fi;
  if Size(P)>=4096 and k=5 then
    B:=AutomorphismGroup(Y);
    Print("SECOND ",[k,D]," |B|=",Size(B)," factors=",Collected(FactorsInt(Size(B))),"\n");
    if IsPGroup(B) then
      Z:=Image(IsomorphismPcGroup(B));
      if not Greedy5(Z,2,k+2,15) then ScreenFail("cover rank witness"); fi;
      Print("SECOND DATA ",Data5(Z,k+2)," (rank lower bound) Z=",AbelianInvariants(Centre(Z)),"\n");
    fi;
  fi;
end;;
for pair12 in [[5,16],[5,32],[5,64],[5,128],[5,256],[6,16],[7,16],[9,32]] do Trial12(pair12[1],pair12[2]); od;
ScreenPass();

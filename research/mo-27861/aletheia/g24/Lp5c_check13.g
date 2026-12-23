Read("Lp5c_check.g");;
RankTables13:=function(k,D)
  local F,g,C,i,j,P,Y,out,w;
  F:=FreeGroup(IsSyllableWordsFamily,k+1);
  g:=GeneratorsOfGroup(F);
  C:=SingleCollector(F,Concatenation([D],List([1..k],i->2)));
  SetPower(C,1,g[k+1]);
  for i in [2..k] do SetConjugate(C,i,1,g[i]*g[i+1]); od;
  P:=RefinedPcGroup(GroupByRws(C));
  Y:=AutSucc(P);
  if k=5 then Y:=AutSucc(Y); fi;
  if not IsPGroup(Y) or Size(Y)>2^21 then ScreenFail("expected a small binary successor"); fi;
  Print("DATA ",[k,D]," ",[Size(Y),NilpotencyClassOfGroup(Y),Size(Centre(Y)),RankPGroup(Y)],"\n");
  g:=Pcgs(Y);
  w:=u->ExponentsOfPcElement(g,u)*List([0..Length(g)-1],i->2^i);
  out:=[];
  for i in [1..Length(g)] do
    for j in [1..i-1] do Add(out,w(Comm(g[i],g[j]))); od;
    Add(out,w(g[i]^2));
  od;
  Print("TABLE ",[Size(P),k,Length(g)]," ",out,"\n");
end;;
for pair13 in [[5,128],[5,256],[9,32]] do RankTables13(pair13[1],pair13[2]); od;
ScreenPass();

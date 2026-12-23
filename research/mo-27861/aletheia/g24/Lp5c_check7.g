Read("Lp5c_check.g");;

Lift5:=function(n,id,k)
  local P,C,D,e1,e2,z,v,L,A,Y,a,b;
  P:=SmallGroup(n,id); C:=CyclicGroup(IsPcGroup,2^k);
  z:=First(Elements(Centre(P)),x->Order(x)=2);
  if Size(Omega(Centre(P),2,1))<>2 then ScreenFail("centre not cyclic"); fi;
  v:=GeneratorsOfGroup(C)[1];
  D:=DirectProduct(P,C);
  e1:=Embedding(D,1); e2:=Embedding(D,2);
  L:=D/Subgroup(D,[Image(e1,z)*Image(e2,v^(2^(k-1)))]);
  if Size(L)<>n*2^(k-1) then ScreenFail("central product"); fi;
  a:=Rank5(P,2,infinity);
  b:=Rank5(L,2,a+2);
  if b>a+1 then ScreenFail("lift rank"); fi;
  A:=AutomorphismGroup(L);
  Print("LIFT ",[n,id,k]," ",Data5(L,b)," |Aut|=",Size(A)," guaranteed rank>=",a+2,"\n");
  if IsPGroup(A) then
    Y:=Image(IsomorphismPcGroup(A));
    if not Greedy5(Y,2,b+1,10) then ScreenFail("no strict witness"); fi;
    Print("LIFTOK ",[n,id,k]," ",Data5(Y,b+1)," (rank lower bound)\n");
  fi;
end;;
for id5 in [328,330] do
  for k5 in [5,6] do Lift5(256,id5,k5); od;
od;
ScreenPass();

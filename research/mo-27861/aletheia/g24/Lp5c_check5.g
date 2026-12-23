Read("Lp5c_check.g");;
Tower5:=function(n,id)
  local P,Y,A,B,a,b,nA,r,S,F;
  P:=SmallGroup(n,id);
  Y:=AutSucc(P);
  a:=Rank5(P,2,infinity);
  b:=Rank5(Y,2,a+1);
  Print("EDGE ",id," ",Data5(P,a)," ",Data5(Y,b)," Z(P)=",AbelianInvariants(Centre(P))," b=",RankPGroup(Centre(P/Centre(P))),"\n");
  if not IsPGroup(Y) or b<>a then ScreenFail("wrong input"); fi;
  A:=AutomorphismGroup(Y);
  nA:=Size(A);
  Print("SECOND ",id," |B|=",nA," factors=",Collected(FactorsInt(nA)),"\n");
  if nA=2^LogInt(nA,2) then
    B:=Image(IsomorphismPcGroup(A));
    S:=Omega(Centre(B),2,1);
    F:=FrattiniSubgroup(B);
    r:=LogInt(Size(S),2);
    Print("Bdata (rank lower bound) ",Data5(B,r)," central rank=",r," s=",LogInt(Index(S,Intersection(S,F)),2),"\n");
    if r<=a and not Greedy5(B,2,a+1,10) then ScreenFail("no strict witness"); fi;
    Print("STRICT ",id," a(B)>=",Maximum(a+1,r),"\n");
  fi;
end;;
for id5 in [328,330] do Tower5(256,id5); od;
ScreenPass();

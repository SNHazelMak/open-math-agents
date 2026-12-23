Read("Lp5c_check.g");;
Export5:=function(Y,n,id)
  local p,l,i,j,g,out,e;
  p:=Pcgs(Y); l:=Length(p);
  if not ForAll(RelativeOrders(p),v->v=2) then ScreenFail("pc orders"); fi;
  e:=function(u) return ExponentsOfPcElement(p,u)*List([0..l-1],i->2^i); end;
  out:=[];
  for i in [1..l] do
    for j in [1..i-1] do Add(out,e(Comm(p[i],p[j]))); od;
    Add(out,e(p[i]^2));
  od;
  Print("TABLE ",[n,id,l]," ",out,"\n");
end;;
Tower8:=function(n,id)
  local P,Y,A,B,d,r,nA;
  P:=SmallGroup(n,id); Y:=AutSucc(P);
  Print("EDGE ",[n,id]," ",Data5(P,Rank5(P,2,infinity))," Z(P)=",AbelianInvariants(Centre(P))," |A|=",Size(Y)," Z(A)=",AbelianInvariants(Centre(Y))," d(A)=",RankPGroup(Y),"\n");
  Export5(Y,n,id);
  A:=AutomorphismGroup(Y);
  nA:=Size(A);
  Print("SECOND ",[n,id]," |B|=",nA," factors=",Collected(FactorsInt(nA)),"\n");
  if nA=2^LogInt(nA,2) then
    B:=Image(IsomorphismPcGroup(A));
    Print("Bdata [order,class,centre,d] ",[Size(B),NilpotencyClassOfGroup(B),Size(Centre(B)),RankPGroup(B)],"\n");
    Export5(B,n,id);
  fi;
end;;
for pair5 in [[512,871],[512,1714],[256,328],[256,330]] do Tower8(pair5[1],pair5[2]); od;
ScreenPass();

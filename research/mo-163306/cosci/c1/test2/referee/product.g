SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
OnlyFunctions:=true;;
Read("cosci/c1/test2/lib.g");;
CheckProduct:=function()
  local i,A,T,Ls,T0,L,J,Q,S,G,N,M,V,D,pr,B,comp,v,L1,L2,types,pairs,P,e,f,X,Y;
  pairs:=[[23,113],[182,112],[184,112],[185,112],[186,112],[304,112],[304,113],[305,113],[1006,195]];
  for i in pairs do
    A:=SmallGroup(128,i[1]);
    Ls:=EvKernelsToC4(A);
    types:=Set(Ls,L->IdGroup(First(MaximalSubgroups(A),H->IsSubset(H,L))));
    Print(i," lifted types ",types," split types ",Set(Ls,L->IdGroup(DirectProduct(L,CyclicGroup(2)))),"\n");
    if not [64,i[2]] in types then continue; fi;
    T:=First(MaximalSubgroups(A),H->IdGroup(H)=[64,i[2]] and ForAny(Ls,L->IsSubset(H,L)));
    J:=First(Ls,L->IsSubset(T,L));
    Print("FOUND ",i," T ",GeneratorsOfGroup(T)," J ",GeneratorsOfGroup(J),"\n");
    Q:=DirectProduct(A,CyclicGroup(2));
    S:=Image(Embedding(Q,1));
    V:=ClosureGroup(Image(Embedding(Q,1),J),Image(Embedding(Q,1),First(GeneratorsOfGroup(T),x->not x in J))*GeneratorsOfGroup(Image(Embedding(Q,2)))[1]);
    Print("V ",IdGroup(V)," Q/V ",AbelianInvariants(Q/V)," S ",IdGroup(S)," |SV| ",Size(ClosureGroup(S,V)),"\n");
    P:=DirectProduct(A,Q);
    e:=Embedding(P,1); f:=Embedding(P,2);
    G:=ClosureGroup(Image(e),Image(f,S));
    N:=ClosureGroup(Image(e,T),Image(f,S));
    M:=ClosureGroup(Image(e),Image(f,V));
    Print("Case 2 ",Size(P)," quotients ",AbelianInvariants(P/M)," ",AbelianInvariants(P/N),
      " |MN| ",Size(ClosureGroup(M,N))," |G| ",Size(G)," TrPM ",TrT(P,M),"\n");
    for L in Ls do
      T0:=First(MaximalSubgroups(A),H->IdGroup(H)=IdGroup(T) and not IsSubset(H,L) and IdGroup(L) in Set(MaximalSubgroups(H),IdGroup));
      if T0=fail then continue; fi;
      X:=ClosureGroup(Image(e,L),Image(f,S));
      Y:=ClosureGroup(Image(e,T0),Image(f,S));
      Print("type ",IdGroup(L)," T0=T? ",T0=T," |G:Y| ",Index(G,Y)," G/X ",AbelianInvariants(G/X),
        " XY=G ",ClosureGroup(X,Y)=G," transfer ",TrT(G,X)," center ",AbelianInvariants(Centre(X))," involutions ",Number(AsList(X),x->Order(x)=2),"\n");
    od;
    return;
  od;
end;;
CheckProduct();;
QUIT;

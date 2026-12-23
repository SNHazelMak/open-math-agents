Read("../screenlib.g");; ScreenSelfTest();;
P1 := function(m) local F,a,b,t,q;
  q:=2^(m-2); F:=FreeGroup("a","b","t"); a:=F.1; b:=F.2; t:=F.3;
  return Image(IsomorphismPcGroup(F/[a^(4*q),b^2,t^2,Comm(a,b),t^-1*a*t*(a^(q+1)*b)^-1,t^-1*b*t*(a^(2*q)*b)^-1]));
end;;
P2 := function(m) local F,a,t,z,N;
  N:=2^(m-1); F:=FreeGroup("a","t","z"); a:=F.1; t:=F.2; z:=F.3;
  return Image(IsomorphismPcGroup(F/[a^(2*N),t^2,z^N,Comm(a,z),Comm(t,z),z^2*a^-(N+4),t*a*t*a*z^-(N/2+1)]));
end;;
for m in [4..10] do
  A:=P1(m); B:=P2(m);
  Print("PRES m=",m," |P1|=",Size(A)," |P2|=",Size(B)," iso=",IsomorphismGroups(A,B)<>fail,"\n");
od;
# positive-control parents: P_m / unique central involution, class and centre
for m in [5,6,7] do
  A:=P1(m); cenA:=Centre(A); w:=Filtered(Elements(cenA),x->Order(x)=2);
  Q:=A/Group(w[1]);
  Print("PARENT m=",m," nInvZ=",Length(w)," |Q|=",Size(Q)," clQ=",NilpotencyClassOfGroup(Q),
        " ZQ=",AbelianInvariants(Centre(Q))," id=",SafeId(Q),"\n");
od;
# alternative ID for m=7 via canonical pc presentations (ANUPQ-free): compare IdGroup not available; use IsomorphismGroups both ways + a non-iso control
A:=P1(7);
Print("ISO2014 ",IsomorphismGroups(A,SmallGroup(512,2014))<>fail,"\n");
c:=Filtered([2000..2030],i->i<>2014 and IsomorphismGroups(A,SmallGroup(512,i))<>fail);
Print("OTHERHITS ",c,"\n");
QUIT_GAP(0);;

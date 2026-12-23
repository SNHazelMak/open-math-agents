Read("../screenlib.g");;
ScreenSelfTest();;
PofN := function(N)
  local F,a,b,z,G,iso;
  F:=FreeGroup("a","b","z");; a:=F.1; b:=F.2; z:=F.3;
  G:=F/[a^(2*N),b^2,z^N,Comm(a,z),Comm(b,z),
        z^2*a^(-N-4),b*a*b*a*z^(-N/2-1)];
  iso:=IsomorphismPcGroup(G);
  if iso=fail then return fail; fi;
  return Image(iso);
end;;
C4ofM := function(m)
  local F,a,b,t,n,q,G,iso;
  F:=FreeGroup("a","b","t");; a:=F.1; b:=F.2; t:=F.3;
  n:=2^m; q:=n/4;
  G:=F/[a^n,b^2,t^2,Comm(a,b),
        t^-1*a*t*a^(-q-1)*b^-1,
        t^-1*b*t*b^-1*a^(-2*q)];
  iso:=IsomorphismPcGroup(G);
  if iso=fail then return fail; fi;
  return Image(iso);
end;;
for m in [4..8] do
  N:=2^(m-1); P:=PofN(N); Q:=C4ofM(m); H:=AutSucc(P);
  B:=DirectProduct(DirectProduct(DihedralGroup(8),CyclicGroup(N/2)),CyclicGroup(2));
  Print("FAMILY m=",m," N=",N," size=",Size(P),
        " isoC4=",IsomorphismGroups(P,Q)<>fail,
        " class=",NilpotencyClassOfGroup(P),
        " centre=",AbelianInvariants(Centre(P)),
        " aut=",Size(AutomorphismGroup(P)),
        " nonfixed=",IsomorphismGroups(H,P)=fail,
        " autForm=",IsomorphismGroups(H,B)<>fail,
        " aut2=",Size(AutomorphismGroup(H)),"\n");
od;
P:=SmallGroup(512,2014);;
Print("MUTANT isoP64=",IsomorphismGroups(P,PofN(64))<>fail,
      " quotient=",IdGroup(P/Centre(P)),
      " code=",CodePcGroup(P),"\n");
ScreenPass();;

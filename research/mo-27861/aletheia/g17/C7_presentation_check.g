Read("../screenlib.g");;
ScreenSelfTest();;
PofNMap := function(N)
  local F,a,b,z,G,iso,P;
  F:=FreeGroup("a","b","z");; a:=F.1; b:=F.2; z:=F.3;
  G:=F/[a^(2*N),b^2,z^N,Comm(a,z),Comm(b,z),
        z^2*a^(-N-4),b*a*b*a*z^(-N/2-1)];
  iso:=IsomorphismPcGroup(G); P:=Image(iso);
  return [P,Image(iso,G.1),Image(iso,G.2),Image(iso,G.3)];
end;;
for e in [3..10] do
  N:=2^e; q:=N/2; L:=PofNMap(N); P:=L[1]; A:=L[2]; B:=L[3]; C:=L[4];
  Y:=C^(q+1)*A^(-q-2);
  ok:=Size(P)=8*N and Order(Y)=2 and Comm(A,Y)=One(P)
      and B*A*B=A^(q+1)*Y and B*Y*B=A^(2*q)*Y;
  Print("PRES e=",e," N=",N," size=",Size(P)," mapC4=",ok,
        " cl=",NilpotencyClassOfGroup(P),
        " Z=",AbelianInvariants(Centre(P)),
        " aut=",AutomorphismGroupPGroup(P).size,"\n");
od;
QUIT_GAP(0);;

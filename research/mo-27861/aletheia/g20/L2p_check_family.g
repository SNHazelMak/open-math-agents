# Additional independent semidirect-product checks above the catalogue sweep.
Read("../screenlib.g");;
ScreenSelfTest();
SizeScreen([200,50]);;
CheckModel := function(E,m)
  local H,N,x,y,rho,f,G,A,C,b;
  H:=CyclicGroup(m); N:=CyclicGroup(m*E);
  x:=GeneratorsOfGroup(N)[1]; y:=GeneratorsOfGroup(H)[1];
  rho:=GroupHomomorphismByImages(N,N,[x],[x^(1+E)]);
  f:=GroupHomomorphismByImages(H,Group([rho]),[y],[rho]);
  G:=SemidirectProduct(H,f,N);
  G:=Image(IsomorphismPcGroup(G));
  if Size(G)<>m^2*E or Size(Center(G))<>E or not IsCyclic(Center(G))
         or NilpotencyClassOfGroup(G)<>2 then Error("presentation"); fi;
  A:=AutSucc(G); C:=Center(A); b:=Maximum(AbelianInvariants(A));
  Print("model E=",E," m=",m," |P|=",Size(G)," |Aut|=",Size(A),
        " expZAut=",Exponent(C)," expAutAb=",b,"\n");
  if Size(A)<>m^3*E/2 or (Exponent(C)=E)<>(m>=4)
       or b<>Maximum(2,E/4) then Error("family"); fi;
end;;
for pair in [[8,8],[16,8],[16,16],[32,4],[32,8],[32,16],[64,8]] do
  CheckModel(pair[1],pair[2]);
od;
Print("L2p FAMILY PASS\n");
QUIT;

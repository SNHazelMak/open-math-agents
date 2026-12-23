SizeScreen([4000,24]);;
RefVerify:=function(mark)
  local P,M,N,D,K,t,u,F;
  P:=mark[1]; M:=mark[2]; N:=mark[3]; t:=mark[4]; u:=mark[5];
  D:=Intersection(M,N); K:=ClosureGroup(M,u);
  Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]);
  Assert(0,Size(P)=16*Size(D) and t in N and not t in K and Order(u)=2 and not u in M);
  F:=Projection(P,1);
  Assert(0,AbelianInvariants(Image(F,M))=[4,4,4,4] and Order(Image(F,t^4))=4);
  Print("order ",Size(P)," dP=",Length(AbelianInvariants(P))," M_ab=N_ab ",AbelianInvariants(M)=AbelianInvariants(N),
    " M first factor ",AbelianInvariants(Image(F,M))," t^4 first factor order ",Order(Image(F,t^4)),"\n");
end;;
Read("iso_control.g");;
RefVerify(RefIso());
QUIT;

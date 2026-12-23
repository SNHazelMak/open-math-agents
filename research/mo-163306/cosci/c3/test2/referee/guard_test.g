Read("independent.g");;
Read("guard_control.g");;
CheckControl:=function(mark)
  local P,M,N,t,K,D,U,i,j;
  P:=mark[1]; M:=mark[2]; N:=mark[3]; t:=mark[4];
  Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]);
  D:=Intersection(M,N); K:=ClosureGroup(M,t^2);
  U:=ClosureGroup(RefT(M),FrattiniSubgroup(M));
  i:=Length(RefI(M)); j:=Length(RefI(N));
  Assert(0,t in N and not t in K and Size(P)=16*Size(D) and i=j and i=63);
  Assert(0,ForAny(RefI(K),x->not x in M) and not t^4 in U);
  Assert(0,ForAll(Filtered(MaximalSubgroups(M),J->IsNormal(K,J)),J->t^4 in J));
  Print("order ",Size(P)," cM=cN=",i," aM=",Log(Index(M,U),2),
        " i(K-M)=",Length(RefI(K))-i," t^4 in U(M)=",t^4 in U,"\n");
end;;
CheckControl(RefGuardMark());
QUIT;

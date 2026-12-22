# F1 with k=m=3, u=1+4*omega. The prescribed N and M=<X,t^4> differ
# in abelianization alone among the draft's five cheap invariants.
F1Near := function()
  local X,g,U,a,C,t,h,P,N,M;
  X:=AbelianGroup(IsPcGroup,[8,8]);
  g:=IndependentGeneratorsOfAbelianGroup(X);
  U:=[[1,-4],[4,-3]] mod 8;
  a:=GroupHomomorphismByImages(X,X,g,List([1,2],j->g[1]^U[1][j]*g[2]^U[2][j]));
  C:=CyclicGroup(IsPcGroup,8);
  t:=MinimalGeneratingSet(C)[1];
  h:=GroupHomomorphismByImages(C,AutomorphismGroup(X),[t],[a]);
  P:=SemidirectProduct(C,h,X);
  N:=ClosureGroup(FrattiniSubgroup(P),Image(Embedding(P,1),t));
  M:=ClosureGroup(Image(Embedding(P,2)),Image(Embedding(P,1),t^4));
  return [P,N,M];
end;

Candidate := function()
  return F1Near()[1];
end;

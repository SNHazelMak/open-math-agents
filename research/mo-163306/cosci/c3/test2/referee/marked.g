Read("independent.g");;
RefMark:=function(mark,iso)
  local P,M,N,Gs;
  P:=mark[1]; M:=mark[2]; N:=mark[3];
  Assert(0,IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and AbelianInvariants(P/N)=[2,2]);
  Assert(0,Size(Intersection(M,N))*16=Size(P));
  Gs:=Filtered(MaximalSubgroups(P),g->IsSubset(g,N));
  RefCheck(P,M,N,Gs,iso,true);
end;;
Read("../../../../aletheia/r9_yes/cand_Q256.g");;
Print("Q256 "); RefMark(Marking9(),false);
Print("53064 "); RefMark(Marking8(),false);
Read("../../../../aletheia/r8_yes/cand_128_1621.g");;
Print("1621 "); RefMark(Marking8(),false);
Read("../../../c1/test1/cand_stem.g");;
RefStem:=function(P)
  local a,m,n,f;
  a:=Pcgs(P);
  m:=a{[1,2,4,5,6,7,8,10,11,12]};
  n:=a{[3,4,6,5,9,8,7,11,10,12]};
  f:=GroupHomomorphismByImages(Subgroup(P,m),Subgroup(P,n),m,n);
  Assert(0,f<>fail and IsBijective(f));
  return [P,Source(f),Range(f)];
end;;
Print("stem "); RefMark(RefStem(Candidate()),true);
# Exercise B and cyclic quotients elsewhere in K without assuming M=N.
RefControl:=function()
  local A,B,C,X,Y,Z,R,f;
  A:=CyclicGroup(8); B:=QuaternionGroup(8); C:=CyclicGroup(4);
  R:=DirectProduct(A,B,C);
  X:=Image(Embedding(R,1)); Y:=Image(Embedding(R,2)); Z:=Image(Embedding(R,3));
  f:=NaturalHomomorphismByNormalSubgroup(R,Subgroup(R,[First(X,x->Order(x)=2)*First(Y,x->Order(x)=2)]));
  return [Image(f),Image(f,ClosureGroup(Y,Z)),Image(f,ClosureGroup(X,Z))];
end;;
Print("B control "); RefMark(RefControl(),false);
Print("completed ",RefStats,"\n");
QUIT;

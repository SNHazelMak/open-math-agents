Read("independent.g");;
RefSig:=G->[Length(RefI(G)),AbelianInvariants(G),AbelianInvariants(Centre(G)),List(LowerCentralSeries(G),Size),AbelianInvariants(FrattiniSubgroup(G)),Collected(List(ConjugacyClasses(G),c->[Order(Representative(c)),Size(c)]))];;
RefDiff:=function(mark)
  local M,N,H,L,h,l;
  M:=mark[2]; N:=mark[3]; H:=RefA(M); L:=RefA(N);
  Assert(0,Length(H)=1 and Length(L)=1);
  h:=RefSig(H[1]); l:=RefSig(L[1]);
  Print("diff H,L ",Filtered([1..Length(h)],i->h[i]<>l[i])," involutions ",h[1]," vs ",l[1]," ab ",h[2]," vs ",l[2],"\n");
end;;
Read("../../../../aletheia/r9_yes/cand_Q256.g");;
Print("Q256 "); RefDiff(Marking9());
Print("53064 "); RefDiff(Marking8());
Read("../../../../aletheia/r8_yes/cand_128_1621.g");;
Print("1621 "); RefDiff(Marking8());
QUIT;

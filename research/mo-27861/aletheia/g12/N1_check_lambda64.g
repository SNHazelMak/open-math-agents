# N1 check 5: the lifting group Lambda(P) = {lambda in Aut Q : lambda pi = pi beta for some beta in Aut P}
# for the covers P -> Q (|P| = 64, Q in {D8,Q8}) whose T-orbit was undecided ("big") in N1_check_cover64.
# By Theorem (c), on a cycle with K = SmallGroup(72,40) or (72,41) (where Aut K maps onto Aut Q),
# Lambda must equal Inn Q, so |Lambda| = 4.  We print |Lambda| for every normal N of index 8 with P/N of
# the given type in each surviving group (a superset of the surviving covers).
Print("GAP ",GAPInfo.Version,"\n");
ids:=[[101,3],[106,3],[106,4],[107,3],[107,4],[110,4],[20,3],[202,3],[203,3],[204,3],[205,3],[207,3],
      [208,4],[211,3],[212,3],[212,4],[22,4],[250,3],[251,3],[252,3],[60,3],[62,3],[63,3],[63,4],
      [65,3],[65,4],[71,3],[72,3],[95,3],[96,3]];;
LambdaSize:=function(P,N)
  local A,S,hom,Q,AQ,gens,L;
  A:=AutomorphismGroup(P);
  S:=Stabilizer(A,N,function(U,a) return Image(a,U); end);
  hom:=NaturalHomomorphismByNormalSubgroup(P,N); Q:=ImagesSource(hom);
  gens:=List(GeneratorsOfGroup(S),a->List(GeneratorsOfGroup(Q),
           q->Image(hom,Image(a,PreImagesRepresentative(hom,q)))));
  AQ:=AutomorphismGroup(Q);
  L:=Subgroup(AQ,List(gens,im->GroupHomomorphismByImages(Q,Q,GeneratorsOfGroup(Q),im)));
  return Size(L);
end;;
tot:=0;; inn:=0;;
for id in ids do
  P:=SmallGroup(64,id[1]);
  Ns:=Filtered(NormalSubgroups(P),N->Size(N)=8 and IdGroup(P/N)=[8,id[2]]);
  l:=List(Ns,N->LambdaSize(P,N));
  tot:=tot+Length(l); inn:=inn+Number(l,x->x=4);
  Print([64,id[1]]," Q=",[8,id[2]]," |Lambda| over its covers: ",l,"\n");
od;
Print("covers examined ",tot,", with Lambda = Inn Q: ",inn,"\n");
Print("DONE\n");
QUIT;

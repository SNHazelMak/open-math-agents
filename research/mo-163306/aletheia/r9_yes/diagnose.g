Read("../../evolve/evaluate.g");;
Check9:=function(p)
  local P,M,N,D,F,H,G,i,v,w,dif,res,good;
  P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4]; F:=DerivedSubgroup(N); H:=DerivedSubgroup(M);
  G:=Filtered(MaximalSubgroups(P),g->IsSubset(g,N));
  v:=EvInv(M); w:=EvInv(N); dif:=Filtered([1..14],i->v[i]<>w[i]);
  Print("GROUP ",Size(P)," ",AbelianInvariants(P)," BASE ",Size(D)," ",AbelianInvariants(D)," ",AbelianInvariants(DerivedSubgroup(D)),"\n");
  Print("MATCH ",EvMatch(v,w)," DIFF ",dif,"\n");
  for i in [1..14] do
    Print("INV ",i," ",v[i]); if i in dif then Print(" vs ",w[i]); fi; Print("\n");
  od;
  res:=[Size(DerivedSubgroup(P)),Size(H),Size(F),Size(Intersection(H,F)),RankPGroup(F),
    NilpotencyClassOfGroup(P),Number(AsList(N),x->not x in D and Order(x)=2)];
  Print("SIZES ",res,"\n");
  good:=[RankPGroup(P) in [3..5],AbelianInvariants(P/M)=[4],AbelianInvariants(P/N)=[2,2],
    Size(ClosureGroup(M,N))=Size(P),D=Intersection(M,N),res[1]>res[3],res[3]>=16,res[4]>1,
    H<>F,res[5]>2 or (Size(P)>=8192 and not IsCyclic(Agemo(DerivedSubgroup(P),2))),
    res[6]>=3,res[7]>0,Centralizer(P,N)=Centre(N),IsSubset(M,Omega(Centre(P),2,1)),
    NilpotencyClassOfGroup(N)>=3 or not IsElementaryAbelian(F),
    Length(G)=3,ForAll(G,g->not IsSubset(F,CommutatorSubgroup(N,g))),Length(Set(G,EvInv))=1];
  Print("CHECKS ",good,"\n");
  if false in good then Error("inadmissible"); fi;
end;;

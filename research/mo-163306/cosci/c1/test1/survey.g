SizeScreen([4000,24]);;
Read("cosci/c1/test1/cand_cross.g");;
OnlyLayer:=true;;
Read("cosci/c1/test1/layers.g");;
ScanCross4:=function()
 local P,a,M,N,e,L,l,W,S,X,Z,R,K,B,gs,T,ou;
 P:=Candidate();a:=Pcgs(P);
 M:=Subgroup(P,a{[1,2,4,5,6,7,8,10,11]}); N:=Subgroup(P,a{[3..11]});
 e:=H4Univ(P); gs:=Concatenation([M,N],List([a[1],a[2],a[1]*a[2]],x->ClosureGroup(N,x)));
 Print("h=",e.h,"\n");
 K:=PreImage(e.onto,Intersection(DerivedSubgroup(M),DerivedSubgroup(N)));
 Print("intersection obstruction ",List([FrattiniSubgroup(K),CommutatorSubgroup(K,e.E)],Y->List(H4Coord(e,Y),v->Sum([1..Length(v)],k->2^(k-1)*IntFFE(v[k])))),"\n");
 for W in gs do
  L:=PreImage(e.onto,W); R:=Centralizer(L,DerivedSubgroup(L));
  S:=List([DerivedSubgroup(L),CommutatorSubgroup(DerivedSubgroup(L),L),FrattiniSubgroup(DerivedSubgroup(L)),DerivedSubgroup(FrattiniSubgroup(L)),Agemo(L,2,2),FrattiniSubgroup(R)],Y->[Size(Image(e.onto,Y)),H4Coord(e,Intersection(e.A,Y))]);
  Print(List(S,p->[p[1],Set(p[2],v->Sum([1..Length(v)],k->2^(k-1)*IntFFE(v[k])))]),"\n");
 od;
end;;
ScanCross4();
QUIT;

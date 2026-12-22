SizeScreen([4000,24]);; LoadPackage("smallgrp");; LoadPackage("io");;
Read("chain.g");;
RRv := function(X) local U; U:=DerivedSubgroup(X); return ClosureGroup(CommutatorSubgroup(U,X),Agemo(U,2)); end;;
EEv := function(X) local f; f:=NaturalHomomorphismByNormalSubgroup(X,DerivedSubgroup(X)); return PreImage(f,Omega(Image(f),2,1)); end;;
LLv := function(X) local U; U:=DerivedSubgroup(EEv(X)); return ClosureGroup(CommutatorSubgroup(U,X),Agemo(U,2)); end;;
for mk in [[2,2],[4,2],[2,4],[4,4]] do
  p:=Chain8(mk[1],mk[2]); P:=p[1]; M:=p[2]; N:=p[3]; D:=p[4]; H:=DerivedSubgroup(D);
  K0:=ClosureGroup(CommutatorSubgroup(H,D),Agemo(H,2));
  invN:=Number(Difference(AsList(N),AsList(D)),x->Order(x)=2);
  dinM:= ForAny(Difference(AsList(N),AsList(D)),x->Order(x)=4 and Order(x^2)=2 and false);
  Print("CHK ",mk," |D|=",Size(D)," invN\\D=",invN," invM\\D=",Number(Difference(AsList(M),AsList(D)),x->Order(x)=2),
    " |M'|=",Size(DerivedSubgroup(M))," |N'|=",Size(DerivedSubgroup(N))," K0=",Size(K0),
    " R=",[Size(RRv(M)),Size(RRv(N))]," L=",[Size(LLv(M)),Size(LLv(N))],"\n");
od;
Print("ALLDONE\n"); QUIT;

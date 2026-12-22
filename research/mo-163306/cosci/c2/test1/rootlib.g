SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
# H3 rooted square-branching signature (same as cosci/c2/gen1/roots.g Root1)
RtSig:=function(X)
 local e,r,c,cl,z,pi,i,a;
 e:=AsSSortedList(X);r:=List(e,x->[]);c:=List(e,x->0);
 for cl in ConjugacyClasses(X) do
  for z in AsList(cl) do c[PositionSorted(e,z)]:=Size(cl);od;
 od;
 pi:=List(e,x->PositionSorted(e,x^2));
 for i in [1..Length(e)] do Add(r[pi[i]],i);od;
 a:=Filtered([1..Length(e)],i->not IsOne(e[i]) and not IsEmpty(r[i]));
 return Collected(List(a,i->[Order(e[i]),c[i],Length(r[i]),Collected(List(r[i],j->[c[j],Length(r[j])]))]));
end;;
# full canonical squaring tree with class-size labels (strictly finer than RtSig)
RtTree:=function(X)
 local e,r,c,cl,z,pi,i,lab,canon,one;
 e:=AsSSortedList(X);r:=List(e,x->[]);c:=List(e,x->0);
 for cl in ConjugacyClasses(X) do
  for z in AsList(cl) do c[PositionSorted(e,z)]:=Size(cl);od;
 od;
 pi:=List(e,x->PositionSorted(e,x^2));
 one:=PositionSorted(e,One(X));
 for i in [1..Length(e)] do if i<>one then Add(r[pi[i]],i);fi;od;
 canon:=function(i) return [c[i],SortedList(List(r[i],canon))]; end;
 return canon(one);
end;;
CaseTwo:=function(P,M,N) return Index(P,Intersection(M,N))=16; end;;
Faithful:=function(N,G)
 local NN;
 NN:=DerivedSubgroup(N);
 return ForAll(G,X->not IsSubset(NN,CommutatorSubgroup(X,N)));
end;;

SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
test := function()
  local A,B,ag,bg,aut1,aut2,act,P,b,q,h,t,c,D,M,N,Gs,ds,result;
  A := DirectProduct(CyclicGroup(4),CyclicGroup(4),CyclicGroup(2));
  B := DirectProduct(CyclicGroup(4),CyclicGroup(2));
  ag := List([1..3],k->Image(Embedding(A,k),GeneratorsOfGroup(Source(Embedding(A,k)))[1]));
  bg := List([1..2],k->Image(Embedding(B,k),GeneratorsOfGroup(Source(Embedding(B,k)))[1]));
  aut1 := GroupHomomorphismByImages(A,A,ag,[ag[1]*ag[2],ag[2],ag[3]]);
  aut2 := GroupHomomorphismByImages(A,A,ag,[ag[1]*ag[3],ag[2],ag[3]]);
  act := GroupHomomorphismByImages(B,Group(aut1,aut2),bg,[aut1,aut2]);
  P := SemidirectProduct(B,act,A);
  b := Image(Embedding(P,2),ag[1]); q := Image(Embedding(P,2),ag[2]);
  h := Image(Embedding(P,2),ag[3]); t := Image(Embedding(P,1),bg[1]);
  c := Image(Embedding(P,1),bg[2]);
  M := Group(b,q,h,c); D := Group(b^2,q,h); N := ClosureGroup(D,t);
  Gs := List([b,c,b*c],u->ClosureGroup(N,u));
  ds := List(Gs,DerivedSubgroup);
  result := Size(P)=256 and Index(P,D)=16 and AbelianInvariants(P/M)=[4] and
            AbelianInvariants(P/N)=[2,2] and DerivedSubgroup(M)=Group(h) and
            DerivedSubgroup(N)=Group(q^2) and IsSubgroup(Centre(P),DerivedSubgroup(P)) and
            List(ds,Exponent)=[4,2,4];
  Print("square-map control ",[IdGroup(P),List(ds,Exponent),result],"\n");
end;;
test();
QUIT;

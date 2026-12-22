SizeScreen([4000,24]);;
Read("cand_equal_involutions_counterexample.g");;
Read("../../evolve/evaluate.g");;
mm := EqualInvolutionsData();;
P := mm[1];; M := mm[2];; N := mm[3];; D := Intersection(M,N);;
f := NaturalHomomorphismByNormalSubgroup(P,N);; Q := Image(f);;
G := List(Difference(Elements(Q),[One(Q)]),q -> PreImage(f,Subgroup(Q,[q])));;
iso := GroupHomomorphismByImages(M,N,mm[4],mm[5]);;
c1 := List(G,H -> Number(H,x -> x^2=One(H)));;
c2 := List(G,H -> Number(H,x -> x^4=One(H)));;
Assert(0,Size(P)=2048 and Index(P,D)=16 and Index(P,M)=4 and Index(P,N)=4 and
         IsNormal(P,M) and IsNormal(P,N) and AbelianInvariants(P/M)=[4] and IsElementaryAbelian(P/N));
Assert(0,not IsSubset(Centre(P),D) and Size(DerivedSubgroup(M))=2 and Size(DerivedSubgroup(P))=8);
Assert(0,iso<>fail and IsBijective(iso) and c1=[48,48,48] and Set(c2)=[256,512]);
Print("Designated pair: |P|=",Size(P)," M~N=",IsBijective(iso)," |D|=",Size(D),
      " |M'|=",Size(DerivedSubgroup(M))," |P'|=",Size(DerivedSubgroup(P)),
      " c1(Gi)=",c1," c2(Gi)=",c2,"\n");
if not IsBound(R2VerifyOnly) then EvMain(); fi;
QUIT;

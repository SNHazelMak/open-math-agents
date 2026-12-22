SizeScreen([4000,24]);;
Read("cand_involution_pullback.g");;
Read("../../evolve/evaluate.g");;
mm := PullbackCandidateData();;
P := mm[1];; N := mm[2];; M := mm[3];;
f := NaturalHomomorphismByNormalSubgroup(P,N);; Q := Image(f);;
G := List(Difference(Elements(Q),[One(Q)]),q -> PreImage(f,Subgroup(Q,[q])));;
Print("Pullback designated pair: index of intersection=",Index(P,Intersection(M,N)),
      " ID(M,N)=",List([M,N],IdGroup)," ab(M,N)=",List([M,N],AbelianInvariants),
      " centre orders=",List([M,N],H -> Size(Centre(H)))," exponent=",List([M,N],Exponent),
      " ID(Gi)=",List(G,IdGroup)," Gi counts=",List(G,H -> Number(H,x -> x^2=One(H))),"\n");
EvMain();
QUIT;

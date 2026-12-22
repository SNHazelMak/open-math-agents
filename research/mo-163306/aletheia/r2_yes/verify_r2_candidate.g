SizeScreen([4000,24]);;
Read("../../evolve/evaluate.g");;
Read("cand_amalgam_128_129.g");;
EvMain();
r := AmFirst;;
P := r.P;;
Print("DESIGNATED ", Size(P), " P/D=", AbelianInvariants(FactorGroup(P,r.D)),
      " P/M=", AbelianInvariants(FactorGroup(P,r.M)), " P/N=", AbelianInvariants(FactorGroup(P,r.N)),
      " M,N=", List([r.M,r.N],IdGroup), " G=", List(r.G,IdGroup),
      " [M',N',P']=", List([r.M,r.N,P],H->Size(DerivedSubgroup(H))),
      " central D=", IsSubset(Centre(P),r.D),
      " rank=", Length(AbelianInvariants(P)), " class=", NilpotencyClassOfGroup(P), "\n");
Print("OVERGROUP TORSION ", List(r.G,H->List([1..LogInt(Exponent(P),2)],
       k->Number(Elements(H),x->x^(2^k)=One(H)))), "\n");
J := DerivedSubgroup(r.N);;
Print("P/N ACTION KERNEL INDEX ", Size(P)/Number(Elements(P),
      p->ForAll(GeneratorsOfGroup(r.N),n->Comm(n,p) in J)), "\n");
QUIT;

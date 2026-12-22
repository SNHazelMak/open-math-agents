SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("evolve/evaluate.g");;
# H5 explicit check on SG(64,83)
P := SmallGroup(64,83);; Ms := EvKernelsToC4(P);; tt := EvTriples(P);;
for tr in tt[2] do for M in Ms do
  N := tr[1];
  if IdGroup(M) <> IdGroup(N) or Size(ClosureGroup(M,N)) <> 64 then continue; fi;
  G := tt[1]{tr[2]}; D := Intersection(M,N); hom := NaturalHomomorphismByNormalSubgroup(P,D); A := Image(hom);
  Us := Set(List(Filtered(Elements(A),a->Order(a)=4),a->PreImage(hom,Subgroup(A,[a]))));
  others := Filtered(Us,u->u<>N);
  for k in [1..3] do
    j := First(others,u->IsSubgroup(G[k],u)); ex := Difference(others,[j]);
    opp := ClosureGroup(ex[1],ex[2]);
    Print("SG(64,83) M=",IdGroup(M)," N=",IdGroup(N)," k=",k," N_k=",IdGroup(j)," G_k=",IdGroup(G[k])," E_opp=",IdGroup(opp),
          " |E_opp|=",Size(opp)," E_opp>=D:",IsSubgroup(opp,D),"\n");
  od;
  Print("----\n");
od; od;
# H10: find C_P(N)=Z(N), C_P(M)=Z(M) at order 128 (first ids)
found := 0;;
for i in [1..2328] do
  if found >= 2 then break; fi;
  P := SmallGroup(128,i);
  if Length(AbelianInvariants(P))<3 or not ForAny(AbelianInvariants(P),a->a mod 4=0) then continue; fi;
  Ms := EvKernelsToC4(P); tt := EvTriples(P);
  for tr in tt[2] do for M in Ms do
    N := tr[1];
    if IdGroup(M)=IdGroup(N) and Size(ClosureGroup(M,N))=128 and Centralizer(P,N)=Centre(N) and Centralizer(P,M)=Centre(M) then
      found := found + 1;
      Print("H10 counterexample SG(128,",i,") M=N=",IdGroup(N)," |Z(M)|=",Size(Centre(M))," |C_P(M)|=",Size(Centralizer(P,M)),
        " G=",List(tt[1]{tr[2]},IdGroup)," N nonabelian ",not IsAbelian(N),"\n");
    fi;
  od; od;
od;
# H11 detail SG(32,32)
P := SmallGroup(32,32);; tt := EvTriples(P);;
for tr in tt[2] do
  G := tt[1]{tr[2]}; N := tr[1];
  if Length(Set(G,IdGroup))=1 and Centralizer(P,N)=Centre(N) then
    A := AutomorphismGroup(N); xs := List(G, g -> First(GeneratorsOfGroup(g), x -> not x in N));
    os := List(xs, x -> ConjugatorAutomorphism(N, x));
    Print("H11 SG(32,32) N=",IdGroup(N)," G=",List(G,IdGroup)," |Aut N|=",Size(A),
      " conj12 ",IsConjugate(A,os[1],os[2])," conj13 ",IsConjugate(A,os[1],os[3])," conj23 ",IsConjugate(A,os[2],os[3]),
      " fixed-pt sizes ",List(os,o->Number(AsList(N),x->Image(o,x)=x)),"\n");
  fi;
od;
QUIT;

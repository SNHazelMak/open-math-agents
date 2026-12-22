SizeScreen([4000,24]);; LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r7_yes/cand_f1_128_1617_1.g");
for nh in [1,2] do
r := BuildF1_128(1617, nh); P := r[1]; M := r[2]; N := r[3]; D := r[4];
W := D / DerivedSubgroup(N);
Print("nh=", nh, " |P|=", Size(P), " d(P)=", RankPGroup(P), " M normal ", IsNormal(P,M), " N normal ", IsNormal(P,N),
 " P/M=", AbelianInvariants(P/M), " P/N=", AbelianInvariants(P/N), " D=M^N ", D = Intersection(M,N),
 " |P'|,|M'|,|N'|,|J| = ", [Size(DerivedSubgroup(P)), Size(DerivedSubgroup(M)), Size(DerivedSubgroup(N)), Size(Intersection(DerivedSubgroup(M), DerivedSubgroup(N)))],
 " P'=M'N' ", DerivedSubgroup(P) = ClosureGroup(DerivedSubgroup(M), DerivedSubgroup(N)),
 " W=", AbelianInvariants(W), " Mab=", AbelianInvariants(M), " Nab=", AbelianInvariants(N),
 " D/M'=", AbelianInvariants(D/DerivedSubgroup(M)), " Z(M)=", AbelianInvariants(Centre(M)), " Z(N)=", AbelianInvariants(Centre(N)),
 " Mder=", AbelianInvariants(DerivedSubgroup(M)), " Nder=", AbelianInvariants(DerivedSubgroup(N)), " PhiM=", AbelianInvariants(FrattiniSubgroup(M)), " PhiN=", AbelianInvariants(FrattiniSubgroup(N)), " CPN=Z(N) ", Size(Centralizer(P,N))=Size(Centre(N)), " CPM=Z(M) ", Size(Centralizer(P,M))=Size(Centre(M)), " Dab=", AbelianInvariants(D), " Did=", IdGroup(D), " exp ", [Exponent(M), Exponent(N)], " class ", [NilpotencyClassOfGroup(M), NilpotencyClassOfGroup(N)], " Om1 ", [Size(Omega(M,2,1)), Size(Omega(N,2,1))], "\n");
od;
QUIT;


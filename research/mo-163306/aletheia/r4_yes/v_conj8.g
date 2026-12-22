SizeScreen([4000,24]);; LoadPackage("smallgrp");;
F := FreeGroup("i","j","k","t");; i:=F.1;; j:=F.2;; k:=F.3;; t:=F.4;;
rels := [i^4, i^2/j^2, j^-1*i*j*i, k^4, t^4, t^-1*k*t*k, Comm(i,k), Comm(i,t), Comm(j,k), Comm(j,t)];;
G := F/rels;; iso := IsomorphismPcGroup(G);; P := Image(iso);;
g := List(GeneratorsOfGroup(G), x -> Image(iso, x));;
tau := GroupHomomorphismByImages(P, P, g, [g[2], g[1]*g[2], g[3], g[4]]);;
Print("tau bijective ", IsBijective(tau), " order ", Order(tau), "\n");
N := Group(g[1]^2, g[3], g[4]);; N := ClosureGroup(N, g[1]^2);;
Print("|N|=", Size(N), " tauN=N ", Image(tau, N) = N, " P/N ", IdGroup(P/N), "\n");
C4 := CyclicGroup(IsPcGroup,4);; c := MinimalGeneratingSet(C4)[1];;
f := GroupHomomorphismByImages(P, C4, g, [c^2, One(C4), One(C4), c]);;
M := Kernel(f);;
Print("IdP ", IdGroup(P), " IdM ", IdGroup(M), " IdN ", IdGroup(N), " MN=P ", Size(ClosureGroup(M,N))=Size(P),
  " moved ", Image(tau,M) <> M, "\n");
Print("|M'|,|N'| ", [Size(DerivedSubgroup(M)), Size(DerivedSubgroup(N))], " ab ", [AbelianInvariants(M), AbelianInvariants(N)],
  " Z ", [AbelianInvariants(Centre(M)), AbelianInvariants(Centre(N))], "\n");
Gs := Filtered(MaximalSubgroups(P), X -> IsSubset(X, N));;
Print("Gi ", List(Gs, IdGroup), "\n");
QUIT;

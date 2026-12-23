SizeScreen([4000,24]);
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/cosci/c1/test1/cand_stem.g");
P := Candidate();
a := Pcgs(P);
M := Subgroup(P, a{[1,2,4,5,6,7,8,10,11,12]});
N := Subgroup(P, a{[3..12]});
G := List([a[1], a[2], a[1]*a[2]], v -> ClosureGroup(N, v));
MaxAb := function(X)
  return Collected(List(MaximalSubgroups(X), H -> AbelianInvariants(H)));
end;
Print("stem |P| ", Size(P), "\n");
Print("Mab ", MaxAb(M), "\n");
Print("Nab ", MaxAb(N), "\n");
Print("G1 ", MaxAb(G[1]), "\n");
Print("G2 ", MaxAb(G[2]), "\n");
Print("G3 ", MaxAb(G[3]), "\n");
Print("Gequal ", MaxAb(G[1])=MaxAb(G[2]) and MaxAb(G[2])=MaxAb(G[3]), "\n");
Print("MNequal ", MaxAb(M)=MaxAb(N), "\n");
# exterior central involution?
D := Intersection(M, N);
Print("escN ", ForAny(Elements(Centre(N)), x -> Order(x)=2 and not x in D), "\n");
Print("CP=Z ", Centralizer(P, N)=Centre(N), "\n");
QUIT;

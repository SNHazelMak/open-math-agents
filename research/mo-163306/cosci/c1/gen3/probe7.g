SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Chermak-Delgado measures m(H)=|H|*|C_P(H)| for M,N and the three overgroups.
CD := function(tag, P, M, N)
  local D, hN, Gs, G, i;
  D := Intersection(M, N);
  Print(tag, " mM=", Size(M)*Size(Centralizer(P,M)),
        " mN=", Size(N)*Size(Centralizer(P,N)),
        " mD=", Size(D)*Size(Centralizer(P,D)),
        " mP=", Size(P)*Size(Centre(P)),
        " |ZM|=", Size(Centre(M)), " |ZN|=", Size(Centre(N)),
        " |CpM|=", Size(Centralizer(P,M)), " |CpN|=", Size(Centralizer(P,N)), "\n");
  hN := NaturalHomomorphismByNormalSubgroup(P, N);
  Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
  i := 0;
  for G in Gs do
    i := i + 1;
    Print(tag, " mG", i, "=", Size(G)*Size(Centralizer(P,G)),
          " |CpG|=", Size(Centralizer(P,G)), "\n");
  od;
end;;

P := SmallGroup(128, 696);
FrP := FrattiniSubgroup(P);
n := 0;
for N in List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel) do
  if not IsSubgroup(N, FrP) then continue; fi;
  for M in List(GQuotients(P, CyclicGroup(4)), Kernel) do
    if Size(M)<>Size(N) or M=N or IdGroup(M)<>IdGroup(N) then continue; fi;
    if IsSubgroup(ClosureGroup(M, FrP), N) then continue; fi;
    n := n+1;
    if n>2 then break; fi;
    CD(Concatenation("SG696#",String(n)), P, M, N);
  od;
  if n>2 then break; fi;
od;

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g9_A1.g");
Q := Candidate();
f := GeneratorsOfGroup(Q);
MM := Subgroup(Q, [f[1]*f[9], f[2], f[3]*f[4]*f[9], f[5]*f[9], f[6], f[7], f[8], f[10]]);
NN := Subgroup(Q, f{[3..10]});
CD("G9A1", Q, MM, NN);
QUIT;

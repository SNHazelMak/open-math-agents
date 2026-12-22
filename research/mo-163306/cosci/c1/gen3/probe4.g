SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

Report := function(tag, P, M, N)
  local D, Fr, K, hN, Gs, G, hPhi, u, ssets, sets, sq, invs, i;
  if not IsNormal(P, M) or not IsNormal(P, N) then
    Print(tag, " not normal\n"); return;
  fi;
  D := Intersection(M, N);
  Fr := FrattiniSubgroup(P);
  K := ClosureGroup(M, Fr);
  Print(tag, " |P|=", Size(P), " |M|=", Size(M), " |N|=", Size(N),
        " |D|=", Size(D), " MN=P ", ClosureGroup(M,N)=P,
        " N<=K ", IsSubgroup(K, N),
        " MeqN ", Size(M)<=256 and IdGroup(M)=IdGroup(N),
        " CpN=ZN ", Centralizer(P,N)=Centre(N),
        " Z<=D ", IsSubgroup(D, Centre(P)), "\n");
  if Index(P, N) <> 4 then Print(tag, " index N not 4\n"); return; fi;
  hN := NaturalHomomorphismByNormalSubgroup(P, N);
  Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
  hPhi := NaturalHomomorphismByNormalSubgroup(P, FrattiniSubgroup(N));
  ssets := [];
  for G in Gs do
    u := First(AsList(G), x -> not x in N);
    Add(ssets, Set(List(AsList(N), nn -> Image(hPhi, (u*nn)^2))));
  od;
  sets := Set(ssets);
  invs := [];
  for G in Gs do
    sq := Set(List(AsList(G), x -> x^2));
    Add(invs, [Length(sq),
               AbelianInvariants(G), Size(DerivedSubgroup(G)),
               Collected(List(AsList(G), Order))]);
  od;
  Print(tag, " nG=", Length(Gs), " distinct-Sigma=", Length(sets),
        " |Sigma|=", List(ssets, Length), "\n");
  Print(tag, " sqcount=", List(invs, x -> x[1]),
        " ab=", List(invs, x -> x[2]),
        " |G'|=", List(invs, x -> x[3]), "\n");
  for i in [1..Length(Gs)] do
    Print(tag, " orders", i, "=", invs[i][4], "\n");
  od;
end;;

# SG(128,696): the classic Case-2 M~N example
P := SmallGroup(128, 696);
FrP := FrattiniSubgroup(P);
Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);
Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);
n := 0;
for N in Ns do
  if not IsSubgroup(N, FrP) then continue; fi;
  for M in Ms do
    if Size(M) <> Size(N) or M = N then continue; fi;
    if IdGroup(M) <> IdGroup(N) then continue; fi;
    if IsSubgroup(ClosureGroup(M, FrP), N) then continue; fi;
    n := n + 1;
    Report(Concatenation("SG696#", String(n)), P, M, N);
  od;
od;
Print("SG696 pairs ", n, "\n");

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/aletheia/r1_yes/cand_equal_involutions_counterexample.g");
data := EqualInvolutionsData();
Report("EQINV", data[1], data[2], data[3]);

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g9_A1.g");
Q := Candidate();
f := GeneratorsOfGroup(Q);
# comment: N = <f3..f10>, M = <f1*f9, f2, f3*f4*f9, f5*f9, f6, f7, f8, f10>
NN := Subgroup(Q, f{[3..10]});
MM := Subgroup(Q, [f[1]*f[9], f[2], f[3]*f[4]*f[9], f[5]*f[9], f[6], f[7], f[8], f[10]]);
Report("G9A1", Q, MM, NN);
QUIT;

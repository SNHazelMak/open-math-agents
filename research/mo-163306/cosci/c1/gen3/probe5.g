SizeScreen([4000,24]);;
LoadPackage("smallgrp");;

# Is N the unique maximal subgroup H of G_v with C_G(H)=Z(H)?
# Also test C_G(H) <= H, and whether Phi(G) characterises nothing.

CheckGV := function(tag, P, N)
  local hN, Gs, G, maxs, H, hits, i, flag;
  if Index(P, N) <> 4 or not IsNormal(P, N) then
    Print(tag, " bad N\n"); return;
  fi;
  hN := NaturalHomomorphismByNormalSubgroup(P, N);
  Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
  i := 0;
  for G in Gs do
    i := i + 1;
    maxs := MaximalSubgroups(G);
    hits := Filtered(maxs, H -> Centralizer(G, H) = Centre(H));
    flag := (Length(hits) = 1 and hits[1] = N);
    Print(tag, " G", i, " max#=", Length(maxs),
          " cent-eq-Z hits=", Length(hits),
          " unique-N ", flag,
          " N-itself ", Centralizer(G, N) = Centre(N), "\n");
  od;
end;;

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
    if Centralizer(P, N) <> Centre(N) then continue; fi;
    n := n + 1;
    if n > 2 then break; fi;
    CheckGV(Concatenation("SG696#", String(n)), P, N);
  od;
  if n > 2 then break; fi;
od;

# order-64 faithful-centralizer slice: how often is N the unique such maximal?
ok := 0; bad := 0; seen := 0;
for id in [1..NumberSmallGroups(64)] do
  P := SmallGroup(64, id);
  FrP := FrattiniSubgroup(P);
  Ms := List(GQuotients(P, CyclicGroup(4)), Kernel);
  if Ms = [] then continue; fi;
  Ns := List(GQuotients(P, ElementaryAbelianGroup(4)), Kernel);
  for N in Ns do
    if not IsSubgroup(N, FrP) then continue; fi;
    nId := IdGroup(N);
    for M in Ms do
      if M = N or Size(M) <> Size(N) or IdGroup(M) <> nId then continue; fi;
      if IsSubgroup(ClosureGroup(M, FrP), N) or ClosureGroup(M, N) <> P then continue; fi;
      if Centralizer(P, N) <> Centre(N) then continue; fi;
      seen := seen + 1;
      hN := NaturalHomomorphismByNormalSubgroup(P, N);
      Gs := List(MaximalSubgroups(Image(hN)), S -> PreImage(hN, S));
      if ForAll(Gs, G -> Number(MaximalSubgroups(G), H -> Centralizer(G, H) = Centre(H) and H = N) = 1
                       and Number(MaximalSubgroups(G), H -> Centralizer(G, H) = Centre(H)) = 1) then
        ok := ok + 1;
      else
        bad := bad + 1;
      fi;
    od;
  od;
od;
Print("ORD64 faithful slice ", seen, " unique-N ", ok, " not ", bad, "\n");

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/cands/g9_A1.g");
Q := Candidate();
f := GeneratorsOfGroup(Q);
NN := Subgroup(Q, f{[3..10]});
CheckGV("G9A1", Q, NN);
QUIT;

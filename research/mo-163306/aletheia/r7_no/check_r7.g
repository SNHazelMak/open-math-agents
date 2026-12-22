SizeScreen([4000,24]);;
LoadPackage("smallgrp");;
Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-urban-umbrella/research/mo-163306/evolve/evaluate.g");;
stats := rec();;
Bump := function(key) if IsBound(stats.(key)) then stats.(key) := stats.(key) + 1; else stats.(key) := 1; fi; end;;
Pat := function(ids) if ids[1]=ids[2] and ids[2]=ids[3] then return "3"; elif ids[1]=ids[2] or ids[1]=ids[3] or ids[2]=ids[3] then return "21"; else return "111"; fi; end;;
TestGroup := function(P)
  local Ms, tt, maxsub, tr, N, M, D, G, idN, Nd, triv, k, u, H, Zn, Zm, CPN, CPM, Pd, Md, nt;
  if Length(AbelianInvariants(P)) < 3 or not ForAny(AbelianInvariants(P), x -> x mod 4 = 0) then return; fi;
  Ms := EvKernelsToC4(P); tt := EvTriples(P); maxsub := tt[1]; Pd := DerivedSubgroup(P);
  for tr in tt[2] do
    N := tr[1]; idN := IdGroup(N); Nd := DerivedSubgroup(N);
    for M in Ms do
      if Size(ClosureGroup(M, N)) <> Size(P) then continue; fi;
      if IdGroup(M) <> idN then continue; fi;
      Bump("cfg");
      D := Intersection(M, N); G := List(tr[2], i -> maxsub[i]);
      H := List(G, g -> Intersection(g, M));
      Bump(Concatenation("Gpat", Pat(List(G,IdGroup)), "_Hpat", Pat(List(H,IdGroup))));
      # number of lines acting trivially on N^ab
      nt := Number(G, g -> IsSubgroup(Nd, DerivedSubgroup(g)) );
      Bump(Concatenation("trivlines", String(nt)));
      # Lemma: G_v' = N' iff v acts trivially on N^ab ; check via commutator [N,u]
      for k in [1..3] do
        u := First(GeneratorsOfGroup(H[k]), x -> not x in D);
        if IsSubgroup(Nd, CommutatorSubgroup(N, Group(u))) <> IsSubgroup(Nd, DerivedSubgroup(G[k])) then Bump("FAIL_Gv'"); fi;
        # |G_v^ab| = 2 |C_{N^ab}(u)|
      od;
      if nt = 3 then
        if Size(ClosureGroup(Pd, Nd)) / Size(Nd) > 2 then Bump("FAIL_triv_index"); fi;
        Md := DerivedSubgroup(M);
        if not ForAll(H, h -> IsSubgroup(Intersection(Md,Nd), DerivedSubgroup(h))) then Bump("FAIL_triv_Hv'"); fi;
        if Md <> Nd and DerivedSubgroup(ClosureGroup(M, FrattiniSubgroup(P))) <> Md then Bump("FAIL_triv_K'"); fi;
        if Md <> Nd and Size(Centre(M)) > 0 and Index(M, ClosureGroup(D, Centre(M))) < 0 then Bump("x"); fi;
        Bump(Concatenation("triv_Md=Nd:", String(Md=Nd), "_Gpat", Pat(List(G,IdGroup))));
      fi;
      Zn := Centre(N); Zm := Centre(M); CPN := Centralizer(P, N); CPM := Centralizer(P, M);
      if CPN = Zn and CPM = Zm then
        Bump("CPN=ZN");
        if Centre(P) <> Intersection(Zn, Zm) then Bump("FAIL_ZP"); fi;
        for k in [1..3] do
          u := First(GeneratorsOfGroup(H[k]), x -> not x in D);
          if Centre(G[k]) <> Centralizer(Zn, u) then Bump("FAIL_ZGv"); fi;
        od;
      fi;
    od;
  od;
end;;
t0 := Runtime();;
for n in [32, 64] do
  for i in [1..NumberSmallGroups(n)] do TestGroup(SmallGroup(n, i)); od;
  Print("order ", n, " done: ", stats, "\n");
od;
for i in [1..NumberSmallGroups(128)] do
  TestGroup(SmallGroup(128, i));
  if Runtime() - t0 > 400000 then Print("stopped at 128 #", i, "\n"); break; fi;
od;
Print("final: ", stats, "\n");
QUIT;


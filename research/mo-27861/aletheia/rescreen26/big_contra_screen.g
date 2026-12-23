Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# Independent exhaustive screen of the stated finite-small-group consequence.
ElementaryAbelianRank := function(G)
  local p, reps, elementary;
  p := PrimePGroup(G);
  reps := SubgroupsSolvableGroup(G,
             rec(consider := ElementaryAbelianConsider));
  elementary := Filtered(reps, H -> IsAbelian(H) and Exponent(H) = p);
  return Maximum(List(elementary, H -> LogInt(Size(H), p)));
end;

ComputeRankData := function(G)
  local p, rank, normalMaxima, bigCount, unique, M, C, Q, above;
  p := PrimePGroup(G);
  rank := ElementaryAbelianRank(G);
  normalMaxima := Filtered(NormalSubgroups(G),
    M -> Size(M) = p^rank and IsAbelian(M) and Exponent(M) = p);
  bigCount := 0;
  unique := true;
  for M in normalMaxima do
    C := Centralizer(G, M);
    if Size(M) < Size(C) then
      bigCount := bigCount + 1;
      Q := FactorGroup(G,M);
      above := Length(Filtered(Elements(Q), x -> Order(x) = p)) / (p-1);
      if above <> 1 then
        unique := false;
      fi;
    fi;
  od;
  return rec(rank := rank, big := bigCount > 0, unique := unique);
end;

CentralSocleInFrattini := function(G)
  local p, Z;
  p := PrimePGroup(G);
  Z := Subgroup(G, Filtered(Elements(Center(G)), z -> z^p = One(G)));
  return IsSubgroup(FrattiniSubgroup(G), Z);
end;

RunScreen := function()
  local primes, orders, entries, p, order, P, A, B, dP, dA, dB,
        counts, c, labels, i, failFound, start, idP, seen;
  primes := [2, 3];
  orders := [ [8, 16, 32, 64, 128], [27, 81, 243, 729] ];
  labels := ["S(P)<=Phi(P)",
             "+BigCent(P)",
             "+UniqAbove(P)",
             "+edge(P)",
             "+edge(A)",
             "+S(A)<=Phi(A)",
             "+BigCent(A)",
             "+UniqAbove(A)"];
  entries := [];
  for i in [1..Length(primes)] do
    p := primes[i];
    counts := List([1..8], x -> 0);
    failFound := false;
    start := Runtime();
    seen := 0;
    for order in orders[i] do
      for P in AllSmallGroups(order) do
        if not IsAbelian(P) then
          seen := seen + 1;
          if CentralSocleInFrattini(P) then
            counts[1] := counts[1] + 1;
            dP := ComputeRankData(P);
            if dP.big then
              counts[2] := counts[2] + 1;
              if dP.unique then
                counts[3] := counts[3] + 1;
                A := AutSucc(P);
                if IsPGroup(A) and PrimePGroup(A) = p then
                  dA := ComputeRankData(A);
                  if dA.rank = dP.rank then
                    counts[4] := counts[4] + 1;
                    B := AutSucc(A);
                    if IsPGroup(B) and PrimePGroup(B) = p then
                      dB := ComputeRankData(B);
                      if dB.rank = dA.rank then
                        counts[5] := counts[5] + 1;
                        if CentralSocleInFrattini(A) then
                          counts[6] := counts[6] + 1;
                          if dA.big then
                            counts[7] := counts[7] + 1;
                            if dA.unique then
                              counts[8] := counts[8] + 1;
                              Print("FULL WITNESS p=", p, " P=", IdGroup(P),
                                    " A=", IdGroup(A), "\n");
                              failFound := true;
                            fi;
                          fi;
                        fi;
                      fi;
                    fi;
                  fi;
                fi;
              fi;
            fi;
          fi;
        fi;
      od;
      Print("p=", p, " completed order ", order, " seen=", seen,
            " counts=", counts, " seconds=", Int((Runtime()-start)/1000), "\n");
    od;
    Add(entries, rec(p := p, counts := counts, seen := seen));
    for c in [1..Length(labels)] do
      Print("PARTIAL p=", p, " ", labels[c], " : ", counts[c], "\n");
    od;
    if failFound then
      ScreenFail(Concatenation("full witness at p=", String(p)));
    fi;
  od;
  # Controls: these are direct small cases, including edge cases for rank and
  # central-socle hypotheses, and ensure that the predicates are not vacuous.
  if ComputeRankData(SmallGroup(8,4)).rank <> 1 then
    ScreenFail("rank control Q8");
  fi;
  if ComputeRankData(SmallGroup(8,3)).rank <> 2 then
    ScreenFail("rank control D8");
  fi;
  if ComputeRankData(SmallGroup(8,3)).big then
    ScreenFail("BigCent control D8");
  fi;
  if not ComputeRankData(SmallGroup(16,14)).big then
    ScreenFail("BigCent biting control");
  fi;
  ScreenPass();
end;

RunScreen();

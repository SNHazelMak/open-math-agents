Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# The sole mutation is the numerical mutation described in Print below.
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

RunMutant := function()
  local primes, orders, p, i, order, P, A, B, dP, dA, dB, ok, witness;
  Print("MUTANT: Edge(P) replaces a(Aut P)=a(P) by a(Aut P)=a(P)+1\n");
  primes := [2,3];
  orders := [ [8,16,32,64,128], [27,81,243,729] ];
  witness := fail;
  for i in [1..Length(primes)] do
    p := primes[i];
    for order in orders[i] do
      for P in AllSmallGroups(order) do
        if not IsAbelian(P) then
          if CentralSocleInFrattini(P) then
            dP := ComputeRankData(P);
            if dP.big and dP.unique then
              A := AutSucc(P);
              if IsPGroup(A) and PrimePGroup(A) = p then
                dA := ComputeRankData(A);
                if dA.rank = dP.rank + 1 then
                  B := AutSucc(A);
                  if IsPGroup(B) and PrimePGroup(B) = p then
                    dB := ComputeRankData(B);
                    if dB.rank = dA.rank
                       and CentralSocleInFrattini(A)
                       and dA.big and dA.unique then
                      witness := IdGroup(P);
                      Print("MUTANT WITNESS P=", witness, "\n");
                      break;
                    fi;
                  fi;
                fi;
              fi;
            fi;
          fi;
        fi;
      od;
      if witness <> fail then break; fi;
    od;
    if witness <> fail then break; fi;
  od;
  if witness <> fail then
    Print("MUTATION WAS ACCEPTED\n");
    ScreenPass();
  else
    ScreenFail("off-by-one mutant has no witness");
  fi;
end;

RunMutant();

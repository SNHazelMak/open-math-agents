Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

# The sole mutation is the numerical mutation described in Print below.
ComputeRankData := function(G)
  local p, reps, elementary, rank, maxima, normalMaxima, bigCount, unique, M, above, C, H;
  p := PrimePGroup(G);
  reps := List(ConjugacyClassesSubgroups(G), Representative);
  elementary := Filtered(reps, H -> IsAbelian(H) and Exponent(H) = p);
  rank := Maximum(List(elementary, H -> LogInt(Size(H), p)));
  maxima := Filtered(elementary, H -> Size(H) = p^rank);
  normalMaxima := Filtered(maxima, M -> IsNormal(G, M));
  bigCount := 0;
  unique := true;
  for M in normalMaxima do
    C := Centralizer(G, M);
    if Size(M) < Size(C) then
      bigCount := bigCount + 1;
      above := 0;
      for H in reps do
        if Size(H) = p * Size(M) and IsSubgroup(H, M) then
          above := above + 1;
        fi;
      od;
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
          dP := ComputeRankData(P);
          A := AutSucc(P);
          if IsPGroup(A) and PrimePGroup(A) = p
             and ComputeRankData(A).rank = dP.rank + 1
             and CentralSocleInFrattini(P) and dP.big and dP.unique then
            B := AutSucc(A);
            if IsPGroup(B) and PrimePGroup(B) = p
               and ComputeRankData(B).rank = ComputeRankData(A).rank
               and CentralSocleInFrattini(A)
               and ComputeRankData(A).big
               and ComputeRankData(A).unique then
              witness := IdGroup(P);
              Print("MUTANT WITNESS P=", witness, "\n");
              break;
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

Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");; ScreenSelfTest();

ElementaryAbelianPRank := function(G, p)
  local best, C, H;
  best := 0;
  for C in ConjugacyClassesSubgroups(G) do
    H := Representative(C);
    if IsElementaryAbelian(H) then
      best := Maximum(best, LogInt(Size(H), p));
    fi;
  od;
  return best;
end;

if ElementaryAbelianPRank(SmallGroup(8, 4), 2) <> 1 then
  ScreenFail("RANK CONTROL Q8");
fi;
if ElementaryAbelianPRank(SmallGroup(8, 3), 2) <> 2 then
  ScreenFail("RANK CONTROL D8");
fi;
if ElementaryAbelianPRank(DirectProduct(SmallGroup(8, 3),
    CyclicGroup(2)), 2) <> 3 then
  ScreenFail("RANK CONTROL D8xC2");
fi;
if ElementaryAbelianPRank(ExtraspecialGroup(3^3, '+'), 3) <> 2 then
  ScreenFail("RANK CONTROL extraspecial 27");
fi;

ScanPrime := function(p, maxExponent)
  local exponent, order, n, i, P, factors, B, abelianFactors, A,
        rankP, rankA, instanceCount;
  instanceCount := 0;
  for exponent in [3..maxExponent] do
    order := p^exponent;
    n := NrSmallGroups(order);
    Print("SCANNING p=", p, " order=", order, " groups=", n, "\n");
    for i in [1..n] do
      P := SmallGroup(order, i);
      if IsAbelian(P) then
        continue;
      fi;
      factors := DirectFactorsOfGroup(P);
      abelianFactors := Filtered(factors,
        B -> Size(B) > 1 and IsAbelian(B));
      if Length(abelianFactors) = 0 then
        continue;
      fi;
      A := AutSucc(P);
      if not (Set(Factors(Size(A))) = [p]) then
        continue;
      fi;
      instanceCount := instanceCount + 1;
      rankP := ElementaryAbelianPRank(P, p);
      rankA := ElementaryAbelianPRank(A, p);
      Print("INSTANCE p=", p, " id=", IdGroup(P),
        " autsize=", Size(A), " ranks=", rankP, ",", rankA, "\n");
      if rankA >= rankP + 1 then
        ScreenFail(Concatenation("MUTANT REJECTED ", String(IdGroup(P)),
          ": a(Aut P)=", String(rankA), " a(P)=", String(rankP)));
      fi;
    od;
  od;
  return instanceCount;
end;

count2 := ScanPrime(2, 7);
count3 := ScanPrime(3, 6);
if count2 + count3 = 0 then
  ScreenFail("NO INSTANCES: MUTANT NOT TESTED");
fi;
Print("MUTANT SURVIVED INSTANCES: ", count2 + count3, "\n");
ScreenPass();

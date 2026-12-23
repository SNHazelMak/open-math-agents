Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

SpecialFamily := function(e, m)
  local c, b, ac, bc, ca, ab, alpha, action;
  c := CyclicGroup(IsPermGroup, m * e);
  b := CyclicGroup(IsPermGroup, m);
  ac := GeneratorsOfGroup(c);
  bc := GeneratorsOfGroup(b);
  if Length(ac) <> 1 or Length(bc) <> 1 then
    ScreenFail("family generators");
  fi;
  ca := AutomorphismGroup(c);
  alpha := First(Elements(ca),
    a -> Image(a, ac[1]) = ac[1] ^ (1 + e));
  if alpha = fail then
    ScreenFail("family action");
  fi;
  action := GroupHomomorphismByImages(b, ca, bc, [alpha]);
  if action = fail then
    ScreenFail("family homomorphism");
  fi;
  ab := SemidirectProduct(b, action, c);
  return ab;
end;

IsTwoAutomorphismGroup := function(p)
  local aa;
  aa := AutSucc(p);
  if IsPGroup(aa) and PrimePGroup(aa) = 2 then
    return aa;
  fi;
  return fail;
end;

d8 := SmallGroup(8, 3);
candidateCount := 0;
cyclicCentreTwoCount := 0;
largeCentreCount := 0;
equalityCount := 0;

for order in [8, 16, 32, 64] do
  for p in AllSmallGroups(order) do
    z0 := Centre(p);
    if not IsAbelian(p)
       and NilpotencyClassOfGroup(p) = 2
       and IsCyclic(z0) then
      aa := IsTwoAutomorphismGroup(p);
      if aa <> fail then
        candidateCount := candidateCount + 1;
        e := Size(z0);

        if e = 2 then
          cyclicCentreTwoCount := cyclicCentreTwoCount + 1;
          if IsomorphismGroups(p, d8) = fail then
            ScreenFail("E=2 group is not D8");
          fi;
          if IsomorphismGroups(aa, d8) = fail then
            ScreenFail("E=2 automorphism group is not D8");
          fi;
        else
          largeCentreCount := largeCentreCount + 1;
          centreExp := Exponent(Centre(aa));
          abelianExp := Exponent(
            FactorGroup(aa, DerivedSubgroup(aa)));

          if Minimum([centreExp, abelianExp]) >= e then
            ScreenFail("E>=4 strict minimum bound");
          fi;
          if centreExp >= e then
            ScreenFail("mutant says centre exponent is strictly below E");
          fi;

          if centreExp = e then
            equalityCount := equalityCount + 1;
            m := RootInt(Size(p) / e);
            rest := m;
            while rest mod 2 = 0 do
              rest := rest / 2;
            od;
            if m * m * e <> Size(p)
               or m < 4
               or m > e
               or rest <> 1 then
              ScreenFail("centre-equality parameter range");
            fi;
            family := SpecialFamily(e, m);
            if NilpotencyClassOfGroup(family) <> 2
               or not IsCyclic(Centre(family))
               or Size(Centre(family)) <> e then
              ScreenFail("constructed family is in wrong class");
            fi;
            if IsomorphismGroups(p, family) = fail then
              ScreenFail("centre equality has wrong group");
            fi;
            if Size(aa) <> m ^ 3 * e / 2 then
              ScreenFail("centre-equality automorphism order");
            fi;
            if abelianExp <> Maximum([2, e / 4]) then
              ScreenFail("centre-equality abelianization exponent");
            fi;
          fi;
        fi;
      fi;
    fi;
  od;
od;

if candidateCount <> 6
   or cyclicCentreTwoCount <> 1
   or largeCentreCount <> 5
   or equalityCount <> 1 then
  ScreenFail("unexpected candidate controls");
fi;

p := SmallGroup(64, 28);
aa := IsTwoAutomorphismGroup(p);
if aa = fail
   or NilpotencyClassOfGroup(p) <> 2
   or not IsCyclic(Centre(p))
   or Size(Centre(p)) <> 4 then
  ScreenFail("selected equality example hypotheses");
fi;
if Exponent(Centre(aa)) <> 4
   or Size(aa) <> 128
   or Exponent(FactorGroup(aa, DerivedSubgroup(aa))) <> 2
   or IsomorphismGroups(p, SpecialFamily(4, 4)) = fail then
  ScreenFail("selected equality example formulas");
fi;

Print("SCREEN DETAILS candidates=", candidateCount,
      " E2=", cyclicCentreTwoCount,
      " E>=4=", largeCentreCount,
      " equality=", equalityCount, "\n");
ScreenPass();

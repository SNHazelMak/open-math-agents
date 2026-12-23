Read("/cygdrive/c/Users/hazelmak/.copilot/repos/copilot-worktrees/open-math-agents/hazelmak-shiny-goggles/research/mo-27861/aletheia/screenlib.g");;
ScreenSelfTest();

CheckLop2 := function(ok, reason)
  if ok <> true then ScreenFail(reason); fi;
end;

ElementaryAbelianRank := function(G, p)
  local H, r, best;
  best := 0;
  for H in AllSubgroups(G) do
    if IsElementaryAbelian(H) then
      r := LogInt(Size(H), p);
      best := Maximum(best, r);
    fi;
  od;
  return best;
end;

MaximumElementarySubgroups := function(G, p)
  local H, r, best, answer;
  best := 0;
  answer := [];
  for H in AllSubgroups(G) do
    if IsElementaryAbelian(H) then
      r := LogInt(Size(H), p);
      if r > best then
        best := r;
        answer := [H];
      elif r = best then
        Add(answer, H);
      fi;
    fi;
  od;
  return [best, answer];
end;

ElementaryAbelianRankThroughCenter := function(G, p)
  local Z, hom, Q, S, H, best, r;
  CheckLop2(Exponent(G) = p, "center rank shortcut requires exponent p");
  Z := Center(G);
  hom := NaturalHomomorphismByNormalSubgroup(G, Z);
  Q := Image(hom);
  best := LogInt(Size(Z), p);
  for S in AllSubgroups(Q) do
    H := PreImage(hom, S);
    if IsElementaryAbelian(H) then
      r := LogInt(Size(H), p);
      best := Maximum(best, r);
    fi;
  od;
  return best;
end;

CheckRankConclusions := function(P, A, p, aA, label)
  local aPData, aP, d, c, delta, F, H, zP, zF, lower, regular;
  CheckLop2(IsPGroup(P) and PrimePGroup(P) = p, Concatenation(label, " source is not the stated p-group"));
  CheckLop2(IsPGroup(A) and PrimePGroup(A) = p, Concatenation(label, " successor is not the stated p-group"));

  aPData := MaximumElementarySubgroups(P, p);
  aP := aPData[1];
  d := RankPGroup(P);
  c := NilpotencyClassOfGroup(P);
  regular := IsRegularPGroup(P);
  lower := (1 - 1/(p^d))*aP;

  CheckLop2(aA >= lower, Concatenation(label, " fractional rank bound"));
  if c < p or regular then
    CheckLop2(aA < aP, Concatenation(label, " mutant strict rank decrease"));
  fi;
  if c = p then
    CheckLop2(aA >= aP, Concatenation(label, " class-p rank decrease"));
  fi;

  delta := aP - aA;
  if delta > 0 then
    F := FrattiniSubgroup(P);
    for H in aPData[2] do
      CheckLop2(IsSubgroup(F, H), Concatenation(label, " maximum-rank subgroup outside Frattini"));
    od;
    zP := LogInt(Size(Omega(Center(P), p)), p);
    zF := LogInt(Size(Omega(Center(F), p)), p);
    CheckLop2(zF >= zP + delta*(p^d - 1), Concatenation(label, " refined central-rank bound"));
  fi;

  Print(label, ": p=", p, " d=", d, " c=", c, " regular=", regular,
        " a=", aP, " aNext=", aA, " lower=", lower, "\n");
  return [aP, aA, d, c, regular];
end;

p := 3;

P0 := SmallGroup(729, 90);
A0 := AutSucc(P0);
aA0 := ElementaryAbelianRank(A0, p);
v0 := CheckRankConclusions(P0, A0, p, aA0, "order-729 irregular class-four edge");
CheckLop2(v0[4] > p and not v0[5], "class-four control did not exercise an unguaranteed-strictness case");

P1 := SmallGroup(729, 173);
A1 := AutSucc(P1);
aA1 := ElementaryAbelianRankThroughCenter(A1, p);
v1 := CheckRankConclusions(P1, A1, p, aA1, "order-729 class-p edge");
CheckLop2(v1[4] = p and not v1[5], "class-p control is not irregular of exact class p");

P2 := SmallGroup(729, 467);
A2 := AutSucc(P2);
aA2 := ElementaryAbelianRankThroughCenter(A2, p);
v2 := CheckRankConclusions(P2, A2, p, aA2, "order-729 regular class-two edge");
CheckLop2(v2[4] < p and v2[5], "class-two strict-growth control has wrong hypotheses");

for q in [3, 5, 7, 11] do
  for n in [1..4] do
    for b in [1..n] do
      product := (2 - 4/(q^2 - 1))^b * (1 - 1/q^2)^(n - b);
      CheckLop2(product > 1, "period-at-most-four class-two counting bound");
    od;
  od;
od;

ScreenPass();

# Ltw2 check 1: compare |Inn P| with |Inn Aut P| and with |Inn F_A(P)|
# = |M:M^B| |B:W|, W = Z(B) cap C_B(M), M = Hom(A,Z(P)), B = Aut P.
# Usage: set LTW_ORDERS (list) and optionally LTW_RANGE before reading.
LoadPackage("autpgrp");;
Twists := [[2],[4],[2,2],[8]];;
L2 := n -> LogInt(n,2);;
Is2Pow := n -> n = 2^LogInt(n,2);;
FixSize := function(B, S)
  return Number(Elements(S), z -> ForAll(GeneratorsOfGroup(B), a -> Image(a,z) = z));
end;;
stats := rec(groups := 0, innviol := 0, fviol := [], mininn := infinity, minF := infinity, eqF := 0, cyc := 0);;
DoGroup := function(P)
  local Z, B, ZB, iP, iB, inv, m, K, z, W, mMB, val, lst;
  if IsAbelian(P) then return; fi;
  B := AutomorphismGroup(P);
  if not Is2Pow(Size(B)) then return; fi;
  stats.groups := stats.groups + 1;
  Z := Centre(P);
  ZB := Centre(B);
  iP := L2(Size(P)/Size(Z));
  iB := L2(Size(B)/Size(ZB));
  if iB - iP < stats.mininn then stats.mininn := iB - iP; fi;
  if false then
    stats.innviol := stats.innviol + 1;
    Print("INNVIOL ", IdGroup(P), " iP=", iP, " iB=", iB, "\n");
  fi;
  for inv in Twists do
    m := Maximum(inv);
    K := B;
    for z in GeneratorsOfGroup(Omega(Z, 2, L2(m))) do
      K := Stabilizer(K, z, OnPoints);
    od;
    W := Intersection(ZB, K);
    mMB := Sum(inv, mk -> L2(Size(Omega(Z,2,L2(mk)))) - L2(FixSize(B, Omega(Z,2,L2(mk)))));
    if not (Exponent(Z) > m and Exponent(W) = Exponent(Z)) then continue; fi;
    stats.cyc := stats.cyc + 1;
    val := mMB + L2(Size(B)/Size(W)) - iP;
    Print("CYC ", IdGroup(P), " A=", inv, " val=", val, " Z=", AbelianInvariants(Z), " W=", AbelianInvariants(W), " ZB=", AbelianInvariants(ZB), " mMB=", mMB, " iP=", iP, " iB=", iB, " logB=", L2(Size(B)), " Z2Z=", L2(Size(UpperCentralSeries(P)[Length(UpperCentralSeries(P))-2])/Size(Z)), " PdZ=", AbelianInvariants(Intersection(DerivedSubgroup(P),Z)), " d=", Length(MinimalGeneratingSet(P)), "\n");
    if val < stats.minF then stats.minF := val; fi;
    if val = 0 then stats.eqF := stats.eqF + 1;
      Print("FEQ ", IdGroup(P), " A=", inv, " expZ=", Exponent(Z), " Z=", AbelianInvariants(Z), "\n");
    fi;
    if val < 0 then
      Add(stats.fviol, [IdGroup(P), inv]);
      Print("FVIOL ", IdGroup(P), " A=", inv, " val=", val, " Z=", AbelianInvariants(Z), " W=", AbelianInvariants(W), " mMB=", mMB, " iP=", iP, " iB=", iB, "\n");
    fi;
  od;
end;;
for n in LTW_ORDERS do
  if IsBound(LTW_LIST) then lst := LTW_LIST; else lst := [1..NrSmallGroups(n)]; fi;
  for i in lst do DoGroup(SmallGroup(n,i)); od;
  Print("DONE order ", n, " ", stats, "\n");
od;
QUIT;



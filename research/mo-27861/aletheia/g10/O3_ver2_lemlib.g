# O3_ver2 lemma brute force. Set ORDERS and OUT before reading.
PrintTo(OUT, "GAP ", GAPInfo.Version, " lemmas ", ORDERS, "\n");
cnt := rec(groups := 0, T2 := 0, T2bad := 0, Tfix := 0, Tfixbad := 0, TV := 0, TVbad := 0,
           T4 := 0, T4bad := 0, T6 := 0, T6bad := 0, T7 := 0, T7bad := 0, half := 0);;
PRank := function(G, N, p)
  return Number(AbelianInvariants(FactorGroup(G, N)), x -> x mod p = 0);
end;;
PQuotKernel := function(G, p)
  local hom, Q;
  hom := NaturalHomomorphismByNormalSubgroup(G, DerivedSubgroup(G));
  Q := Image(hom);
  return PreImage(hom, Subgroup(Q, List(GeneratorsOfGroup(Q), x -> x^p)));
end;;
IsPPow := function(x, p) return x = 1 or Set(Factors(x)) = [p]; end;;
Analyse := function(G, tag)
  local z, p, A, inn, out, gz, fixZ, PA, r, M, a, x, rM, N0, H, AH, outH, Q, zq, rk;
  z := Centre(G); p := Size(z);
  if not IsPrimeInt(p) or IsCyclic(G) then return; fi;
  cnt.groups := cnt.groups + 1;
  A := AutomorphismGroup(G);
  inn := Size(G)/p; out := Size(A)/inn;
  gz := First(AsList(z), y -> y <> One(G));
  fixZ := ForAll(GeneratorsOfGroup(A), a -> Image(a, gz) = gz);
  if IsSolvableGroup(A) then PA := Image(IsomorphismPcGroup(A)); else PA := Image(IsomorphismPermGroup(A)); fi;
  r := Size(Centre(PA));
  # Section 1: |Z(Aut G)| prime => equals p or divides p-1
  if IsPrimeInt(r) then
    cnt.T2 := cnt.T2 + 1;
    if not (r = p or (p-1) mod r = 0) then cnt.T2bad := cnt.T2bad + 1; AppendTo(OUT, "BAD_T2 ", tag, "\n"); fi;
  fi;
  if IsPPow(out, p) then
    # Section 2: Out a p-group => Aut fixes Z pointwise, and Z(Aut) = V^Out
    cnt.Tfix := cnt.Tfix + 1;
    if not fixZ then cnt.Tfixbad := cnt.Tfixbad + 1; AppendTo(OUT, "BAD_FIX ", tag, "\n"); fi;
    M := ClosureGroup(DerivedSubgroup(G), z);
    for a in GeneratorsOfGroup(A) do
      for x in GeneratorsOfGroup(G) do M := ClosureGroup(M, Image(a, x) * x^-1); od;
    od;
    M := NormalClosure(G, M);
    rM := PRank(G, M, p);
    cnt.TV := cnt.TV + 1;
    if r <> p^rM then cnt.TVbad := cnt.TVbad + 1; AppendTo(OUT, "BAD_V ", tag, " r=", r, " pred=", p^rM, "\n"); fi;
  fi;
  if out = 1 then
    # Section 4: Out K = 1 => K not nilpotent and Z(K/Z) has order p^rank_p(K/K'Z)
    cnt.T4 := cnt.T4 + 1;
    Q := FactorGroup(G, z); zq := Size(Centre(Q));
    rk := PRank(G, ClosureGroup(DerivedSubgroup(G), z), p);
    if IsNilpotentGroup(G) or zq <> p^rk then cnt.T4bad := cnt.T4bad + 1; AppendTo(OUT, "BAD_T4 ", tag, "\n"); fi;
    if zq = p then
      cnt.half := cnt.half + 1;
      AppendTo(OUT, "HALF ", tag, " L=K/Z: |Out L|=", Size(AutomorphismGroup(Q))*p/Size(Q),
        " rank_p(L/L')=", Number(AbelianInvariants(Q), x -> x mod p = 0), "\n");
    fi;
  fi;
  # Section 3: centre complemented => |Out G| = |Out H| |Hom(H,C_p)| (p-1)
  N0 := PQuotKernel(G, p);
  if not IsSubset(N0, z) then
    H := FactorGroup(G, z);
    AH := AutomorphismGroup(H); outH := Size(AH)/Size(H);
    cnt.T6 := cnt.T6 + 1;
    if out <> outH * p^Number(AbelianInvariants(H), x -> x mod p = 0) * (p-1) or Size(Centre(H)) <> 1 then
      cnt.T6bad := cnt.T6bad + 1; AppendTo(OUT, "BAD_T6 ", tag, "\n");
    fi;
    if IsPPow(out, p) and Number(AbelianInvariants(H), x -> x mod p = 0) >= 1 then
      cnt.T7 := cnt.T7 + 1;
      # with V_G = Hom(H,C_p) nontrivial (as in the proof): forced p = 2, out in {2,4}; out = 2 => Aut G ~ G
      if p <> 2 or not out in [2, 4] or (out = 2 and IdGroup(PA) <> IdGroup(G)) then
        cnt.T7bad := cnt.T7bad + 1; AppendTo(OUT, "BAD_T7 ", tag, " out=", out, "\n");
      fi;
      AppendTo(OUT, "SPLIT_PPOW ", tag, " out=", out, "\n");
    fi;
  fi;
end;;
for n in ORDERS do
  for i in [1..NrSmallGroups(n)] do Analyse(SmallGroup(n, i), [n, i]); od;
  AppendTo(OUT, "order ", n, " ", List(RecNames(cnt), x -> [x, cnt.(x)]), "\n");
od;
AppendTo(OUT, "DONE ", cnt, "\n");
QUIT;


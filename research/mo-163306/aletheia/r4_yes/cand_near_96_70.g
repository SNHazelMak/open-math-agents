# Symmetric split family (draft 2, Sec. 4.3): H = SmallGroup(96,70), U = SmallGroup(32,2), hom class 20 (index 19).
# P = Sylow-2 of U x| H, |P| = 1024, class 3, |P'| = 32. Closest observed near-miss in region |M'| >= 8:
# M = SG(256,7668), N = SG(256,10515): same |M'|, abelianization, centre order, but exp 4 vs 8, M' = C2^3 vs N' = C4xC2.
Candidate := function()
  local H, U, A, homs, S;
  H := SmallGroup(96, 70); U := SmallGroup(32, 2); A := AutomorphismGroup(U);
  homs := AllHomomorphismClasses(H, A);
  S := Image(IsomorphismPcGroup(SemidirectProduct(H, homs[20], U)));
  return SylowSubgroup(S, 2);
end;

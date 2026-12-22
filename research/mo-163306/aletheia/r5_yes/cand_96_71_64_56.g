# Round 5 YES draft 2 near-miss: H = SmallGroup(96,71), U = SmallGroup(64,56), hom class index 2 (cnt=1 in d1.out).
# P = Sylow-2 of U x| H, |P| = 2048. 24 moved and 8 fixed C4-kernels (all with tau(D) = D, D abelian) agree with N on
# |X'|, X^ab, X'^ab and exponent; first separator is the centre: Z(M)^ab = C2^4 x C4 vs Z(N)^ab = C2^6.
Candidate := function()
  local H, U, A, homs, S;
  H := SmallGroup(96, 71); U := SmallGroup(64, 56); A := AutomorphismGroup(U);
  homs := AllHomomorphismClasses(H, A);
  S := Image(IsomorphismPcGroup(SemidirectProduct(H, homs[2], U)));
  return SylowSubgroup(S, 2);
end;

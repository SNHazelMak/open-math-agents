# Dead ends (do not repeat)
1. Linear/QP relaxations in q(z) = |c(z)|^2/25 (normalisation, symplectic-Fourier self-duality, per-Lagrangian
   collision s_L): the uniform q on z != 0 satisfies all of them and gives P = 1/13. No improvement possible.
2. Lagrangian frame bound P >= g(s_L): the average of s_L over the 156 Lagrangians is exactly 1/13 (2-design), so
   balanced states defeat it.
3. Level-4 symmetric relaxation: P = <psi^{x4}|T|psi^{x4}>, lambda_min(Pi_sym T Pi_sym) = -1 on Sym^4(C^25)
   (analysis/sym_level4.py). Useless without product-state (DPS/PPT) constraints.
4. P is NOT affine in the stabilizer 8th moment m4 = sum_S |<S|psi>|^8 (fit residual 0.019,
   analysis/stab_moments.py); for p = 5 = 1 mod 4 the Clifford t=4 commutant has extra elements. m2 = 12 constant.
5. Disproof by local search (round 0 and evolve rounds): every method reaches 49/625 and none goes below.

# Shared notebook (VERIFIED results only; maintained by the conference agent)
Current rigorously proven lower bound: L = 1/13 = 0.0769230769 (trivial; Cuffaro–Fuchs / Wang–Li). Target 49/625 = 0.0784.

## Standard facts (seeded by the coordinator; easy to re-derive)
- Write q(z) = |c(z)|^2 for z = (u,v) in F_5^4, with c as in the problem. Then q(0) = 1, sum_z q(z) = 25, and
  P = (1/25) sum_z q(z)^2 = (1/25)(1 + S) where S = sum_{z != 0} q(z)^2. Target: S >= 24/25. Cauchy–Schwarz gives
  S >= 24^2/624 = 12/13, which is the 1/13 bound.
- Equality cases: an Alltop/MUB fiducial has q = 1/25 on 600 points and q = 0 on a Lagrangian minus the origin, so
  S = 24/25. A WH(Z_5^2)-covariant SIC would have q = 1/26 on all 624 points.
- Self-duality: for pure states sum_z q(z) omega^{[z,w]} = 25 q(w). The uniform q = 1/26 satisfies this, so linear
  and quadratic constraints in q alone cannot beat 1/13 (see dead_ends.md).
- Lagrangian structure: there are 156 Lagrangians, and each nonzero z lies in exactly 6 of them. For each Lagrangian
  L, let p^L be the outcome distribution of psi in L's stabilizer basis (25 outcomes). Then q restricted to L equals
  |p^L-hat|^2 (the squared characteristic function of p^L on the dual group of L), and
  sum_{z in L} q(z) = 25 sum_j (p^L_j)^2. Numerically checked: sum_L sum_j (p^L_j)^2 = 12, the 2-design value.
  So S = (1/6) sum_L sum_{z in L, z != 0} |p^L-hat(z)|^4. The difficulty lies in the consistency of the 156
  distributions p^L, which must all come from one pure state.
- The full pure-state constraint in c is twisted convolution: rho^2 = rho is equivalent to
  sum_w c(w) c(z-w) tau^{[w,z]} = 25 c(z) (up to the phase convention in engine/core.py; verify before use).

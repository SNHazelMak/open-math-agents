# Literature (two-ququint maximal SRE)
- KRMM: Knipfer, Roman, Matcheva, Matchev, arXiv 2607.07197 (2026), §IV.1. Numerical maxima of M2 for 2 qudits:
  d=5 value ln(625/49), six permutation-inequivalent maxima in Schmidt space, "no formal proof". d=3: ln(81/17).
- Liu, Low, Yin, arXiv 2502.17550, "Maximal magic for two-qubit states": STRONG NUMERICAL EVIDENCE (not a proof)
  that max M2 = ln(16/7) for 2 qubits; maximisers are WH-MUB fiducials (480 states).
- Wang & Li 2023; Cuffaro & Fuchs arXiv 2412.21083: M2 <= ln(d^2 (d^2+1)/(2 d^2)) i.e. P >= 2/(D+1) with D = 25
  (here 1/13). Equality iff |<psi|W_z|psi>|^2 = 1/(D+1) for all z != 0 (a WH(Z5^2)-covariant SIC fiducial).
- Busoni et al. arXiv 2603.09155; Erew & Goldstein arXiv 2512.19657; Feng & Luo (group frames / magic) — related SRE
  bounds, not yet checked for improvements over 2/(D+1).
- Gross, Nezami, Walter (Schur–Weyl duality for the Clifford group, CMP 2021): t=4 commutant of the Clifford group
  for odd d is spanned by R(T) for stochastic Lagrangian subspaces T; for p = 1 mod 4 (here p=5) there are extra
  elements beyond the "anti-identity" (since sqrt(-1) is in F_5).
- Godsil & Roy, quant-ph/0511004 (equiangular lines, MUBs, spin models). Whether SICs covariant under the
  elementary-abelian Heisenberg group of F_5^4 exist in d=25: NOT resolved here; numerics (4000 starts) never get
  near P = 1/13 (min 49/625).

## Round 7 (literature team)
Zhu 1003.3591 requires prime d (25 not prime); Godsil-Roy 2009 gives constructions only; 2603.09155 is conjectural (min non-local magic); 2512.19657 gives critical-point (extremality) statements only; 2607.07197 d=5 numerical. No improvement of 1/13 found. See notes/teams/literature/round7.md.

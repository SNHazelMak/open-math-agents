# Literature team, round 7 (web/arXiv check; no new computation)

Result: no theorem found that improves 1/13. Rigorous L stays 1/13. No scripts were run (nothing to save as .out).

## What was checked (fetched or searched this round)
1. **Zhu, "SIC POVMs and Clifford groups in prime dimensions", arXiv:1003.3591 (J. Phys. A 43, 305305).**
   Hypothesis: the dimension is a **prime** (and != 3 for the uniqueness statement). Then each group-covariant SIC is
   covariant under a unique Heisenberg-Weyl group and its symmetry group lies in the Clifford group.
   Here d = 25 is not prime, so the theorem does **not apply**. The label group F_5^4 (elementary abelian) is not the
   cyclic Z_25 Weyl group. Nothing in the abstract or snippets excludes or forces a WH(Z_5^2)-covariant SIC in d = 25.
   (Only the abstract and search snippets were read; I did not read the full proofs.)
2. **Godsil & Roy, "Equiangular lines, mutually unbiased bases, and spin models", Eur. J. Combin. 30 (2009), quant-ph/0511004.**
   Abstract content: (v,k,1)-difference sets give k^2-k+1 equiangular lines in C^k (Konig); semiregular relative
   difference sets (k,n,k,lambda) from commutative semifields give n+1 MUBs; spin models give 3 MUBs.
   These are **existence/constructions** results. They give no non-existence theorem for covariant SICs and no
   inequality on P. They do not address WH(Z_5^2)-covariant SICs in d = 25. Hypotheses (difference sets, semifields) do not
   bear on the lower bound.
3. **Busoni, Gargalionis, Wallace, White, arXiv:2603.09155 (PRA 114, 042414).** Abstract: *conjectured* analytic formulae
   for non-local magic of prime-dimension bipartite states, "Schmidt-aligned state attains the minimum over local
   unitaries" with numerical support for qutrits and ququints. It is about the **minimum** non-local magic, and is
   conjectural. No lower bound on P (upper bound on M2) is given. Not useful.
4. **Erew & Goldstein, arXiv:2512.19657.** Abstract: G-covariant functionals, G-invariant pure states are *extremal*
   (critical) for stabilizer Renyi entropies; classifies Clifford-stabilizer states for qubits, qutrits, ququints
   and two qubits; **conjectures** that SIC fiducials are Clifford-stabilizer states. This is a critical-point statement
   (the gradient vanishes), not a global bound. Useful to know that WH-covariant Alltop-type fiducials are critical
   points, but it gives no inequality, and the paper's 2-ququint classification (as far as the abstract shows) does not
   include d=25 as a single qudit.
5. **Knipfer-Roman-Matcheva-Matchev, arXiv:2607.07197.** Abstract: d=3 value ln(81/17) analytic; d=5 only "numerical analysis ... six
   permutation-inequivalent maxima with M2 = ln(625/49)"; conjectures ln[d^4/(2d^2-1)] for prime d. No proof for d=5,
   no new bound.

## Conclusions
- Hypothesis failures: Zhu needs prime dimension (25 is not prime); Godsil-Roy is a construction paper; the three 2025-26
  papers are numerical/conjectural/critical-point statements. None yields a quantitative inequality P >= 1/13 + epsilon.
- Reminder (not new): P = 1/13 would need a WH(Z_5^2)-covariant SIC fiducial in C^25. Known d=25 SICs are
  not claimed here to be covariant under that elementary abelian group; this was not verified and I would not
  rely on it. Excluding it rigorously (so that P > 1/13 strictly, possibly with a gap) would be a purely
  algebraic/number-theoretic question: the SIC equations for the F_5^4 Heisenberg group. A strict gap would still be
  non-quantitative via compactness.

## Rigorous claims
- None new. L = 1/13.

## Next steps
- Read Appleby's work on SICs and the WH group with non-cyclic label groups (Z_p x Z_p in d=p^2; e.g. Appleby, Dang,
  Fuchs "Symmetries of SICs" / Grassl "Tomographically overcomplete..."), and Scott-Grassl's d=25 data, to see if a
  WH(Z5^2) SIC is known to be nonexistent (known literature on d=4, Z2xZ2 SICs exists; d=9, 16, 25 covariance under
  non-cyclic groups is the relevant case). Then a rigorous gap could come from Groebner/interval treatment of the
  SIC equations (finite, algebraic), turning 1/13 into 1/13 + delta via a compactness-free argument.

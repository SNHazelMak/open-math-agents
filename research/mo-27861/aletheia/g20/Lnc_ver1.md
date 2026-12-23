# Lnc — independent verification (ver1)

**Verdict: correct.** I found no fatal, serious or fixable gaps. The remarks below are cosmetic or clarifying.

Claim reviewed: `Lnc_gen.md`. It states:

- a kernel-only recursion for nondirect class-two covers (§§1–3), including the descent to B = 1 and the realisation via N1f (a1)/(a2) and Lemma R;
- the bound |N| ≥ p^(2d²+d+4) on the kernel of any such periodic orbit (§4).

## A. Proof check, step by step

1. **§1 section and twist (sound).**
   - (q, φ_q) is a valid section of T_Q(Y) → Q.
   - It kills Z(Q), and (z, id) is central.
   - ψ_q is a well-defined automorphism, and q ↦ ψ_q is a homomorphism. I checked this against GAP's right-action convention.
   - Formulas (1) and (2) and the group law follow.
2. **(3)/(4) (sound).**
   - The correction term is a shear in Hom(Q, C) fixed by ψ.
   - The double commutator vanishes. This uses [q^{-1}, Q] = [q, Q] in class two.
   - (4) follows.
3. **§2 fixed-implementer property (sound, and more general than stated).**
   - The output has fixed implementers for *any* split input whose action α kills Z(Q).
   - Proof sketch: a_x commutes with ψ_q, so f commutes with a_x. Hence t(y) ∈ Z(N), so t is a homomorphism killing Q′.
4. **D ≤ ker α⁺ ≤ D⁺ (sound).**
   - This holds for inputs with fixed implementers.
   - Consequences: D is constant around a periodic orbit, and ker α = D at each member.
   - Z(Q/B) = D/B and |Q:D| ≥ p² follow.
   - The |Q| = p³ special case (D = Z(Q), B = 1) is right.
5. **§3 descent (sound).**
   - C_P(N) = Z(N)s(D) and [C_P(N), P] = s(B). These are intrinsic, so descent is canonical.
   - Descent is a bijection compatible with (2).
   - The pullback Q ×_{Q/B} P̄ is an isomorphism.
   - Least period is preserved.
6. **§3 realisation (sound).**
   - Via N1f (a1)/(a2) and Lemma R, a periodic orbit gives an honest counterexample G.
   - G has no DirectShape: a decomposition K′×N′ would make G/γ_∞ → G/(Z_∞γ_∞) split as a direct projection, which the construction excludes.
7. **(6) (sound).**
   - Inn N·α(Q) has order |N:C|·|Q:D|.
   - The restriction kernel is Hom(Q, C).
   - Orbit-stabiliser gives the inequality.
   - This needs α to fix Z(N) pointwise, which holds in the setting.
8. **Exponent lemma (sound).**
   - For w ∈ Z(R), write w(y) = y·b(y). Then b kills C[m], hence C[p], and the binomial expansion gives w^{p^e} = 1.
   - So exp Z(R) ≤ exp C. Around a periodic orbit this forces exp to be constant.
   - It also forces p^e > m; otherwise |N⁺| ≥ p³|N| at every step, which is impossible on a cycle.
9. **(7) (sound).**
   - A ∩ Z(R) has rank d·f.
   - w^{p^{e−1}} is a non-identity element fixing s(Q) pointwise, so it is not a shear. Hence r⁺ ≥ df + 1.
   - b(s(x)) ∈ C[m] holds because b kills s(Q′).
10. **(8) and the arithmetic chain (sound).**
    - dr + 3 + dr₋ − df₋ + 1 ≥ (d−1)r + dr₋ + 5 ≥ 2d² + d + 4.
    - For Q ∈ {D8, Q8} (d = 2, p = 2) this gives |N| ≥ 2^14.
    - The screener's "sharp order-16384" refers to sharpness of this *arithmetic* chain. It does not show that such a kernel exists. The mutant test therefore only checks the arithmetic; it does not discriminate the group theory.

## B. Re-running the author's checks

11. Re-ran checks 1, 2 and 4 (`Lnc_ver1_rerun{1,2,4}.out`). All three are byte-identical in content to the author's outputs:
    - CHECK1 PASS: 14 rows.
    - CHECK2 PASS: K = 1152, |Aut G| = 18432.
    - CHECK4 PASS: inner / twist / inflate / mutant rows identical.

    Check 3 was not re-run.

## C. Independent harness (`Lnc_ver1_lib.g`)

The harness was written from scratch. For each split cover P = S ⋉ N, it computes R(P) as the intersection of coset point-stabilisers inside Stab_Aut(N)(Z(N)), and builds the successor P⁺ = R ⋊ ψ(S) as a pc group. At each level it checks:

- FIout and (4), with the double commutator computed as a subgroup;
- FIin and D, (5), and R fixing s(B);
- (6) where Z(N) ≤ Z(P);
- exp Z(R) ≤ exp(Z(P) ∩ N);
- (7) where applicable, and (8);
- descent, |R(P/s(B))| = |R(P)|, and [C_P(N), P] = B.

12. **Run A** (order-32 covers of order-8 quotients and order-81 covers of order 27, depth 2):
    - 208 tested, 0 failures.
    - Passing counts: FIout 208, (4) 208, (5) 146, (6) 146, (8) 208, exponent 208, descent 110.
13. **Run C** (order-243 covers of order 27, depth 1): 144 tested, 0 failures.
14. **Run E** (order 32, depth 3, with level-to-level checks):
    - 208 tested, 0 failures.
    - Outputs have FIin: 110/110.
    - D monotone along chains: 110/110.
    - ker α⁺ = D⁺ held in 92 outputs. In 18 outputs it was strict. This is allowed, since only ker α⁺ ≤ D⁺ is claimed off-cycle.
15. **Run B** (order-64 covers, depth 1): hit its time limit (1500 s) before printing any statistics, so it gives no evidence either way. None of my processes remain running.
16. **Run D** (custom actions aimed at exercising (7)): hit the 900 s limit inside AutomorphismGroup / AllHomomorphismClasses before producing output.
    - (7) was therefore never applicable in any finished run. It was verified by hand only (item 9).

## D. Remarks (cosmetic)

17. The theorem is about class-two (descended) quotients Q₀. Part 3's necessity direction holds only over Q₀. This is stated in the claim, but it deserves to be more prominent.
18. The hypotheses of the test in part 3 include the fixed-implementer property. Sufficiency does not need it, so it could be dropped.
19. No periodic orbit is small enough to compute. All machine checks test only the per-step identities and inequalities, never an actual cycle. This is inherent, not a defect.
20. Several lemmas (the exponent lemma, (7), (8)) hold for any split input with α killing Z(Q), not just on cycles. Stating them that way would simplify reuse.

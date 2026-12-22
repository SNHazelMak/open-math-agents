# Referee report: H1, Clifford orbit equations with higher Frobenius–Schur indicators (cosci/c1/test3)

The referee comes from a different model family than the author. I read `aletheia/CONTEXT.md` in full and all of `report.md`. The author's scripts and the official evaluator were re-run, my own GAP tests are in `referee/`, and the proofs were checked line by line.

## 1. Mechanical screening

| item | command | result |
|---|---|---|
| evaluator (OFFICIAL `evolve/evaluate.g`, copied to `referee/evolve/`) | `cand_axis1.g` | 19, "Case-2 pair with \|N'\| <= 8", \|P\|=2048. Matches `cand_axis1.eval`. |
| | `cand_axis2.g` | 19, \|P\|=1024. Matches. |
| | `cand_h1weak.g` | 10, "d(P)>5 too many N", \|P\|=1024. Matches. |
| `gen1/probe.g` (rerun → `referee/probe_rerun.out`) | | Metrics for SG(128,696), order-2048, g9_A1, g9_B1 and g8_A0 are identical to `probe.log`. |
| `weak.g` (rerun → `referee/weak_rerun.out`) | | Kernels SG(256,27221) and SG(256,27041), with centres C2^3 and C2^4. Kernel FS profiles are equal and the three overgroup FS profiles are equal. The overgroups are pairwise non-isomorphic: `MATCH`. Reproduces `weak.log`. |
| `pathforms.py` (rerun → `referee/pathforms_rerun.out`) | | Byte-identical counts: [13056, 9304, 1921, 1689, 26]; bounds {64:104, 128:536}; alternative [748, 23, 995]. |

Note: the author's local `test3/evolve/evaluate.g` is an older copy, without the r8 filters. The official evaluator gives the same scores, so this has no effect.

No candidate is a witness. Every candidate score is ≤19.

## 2. Referee's own GAP tests (`referee/*.g`, outputs `*.out`; each under 15 min)

1. **`t_indicators.g`: index-two Clifford indicator formulas.**
   - Setup: all nonabelian groups of order 16, 32 and 64, with up to three index-two subgroups each, and every k with 2^k ≤ exp.
   - The power sums ν, a_{v,k} are computed by summing over **all** elements.
   - Fixed χ: exactly two extensions, each with indicator (ν+a)/2. Two-orbit: a single induced character with indicator ν+a. Also tested that a_{v,1}=0 whenever χ^v ≠ χ̄.
   - Result: 41,538 checks (including 7,094 vanishing checks), **0 failures**.
   - D-level law tested on 24 Case-2 markings of order 128 with nonabelian D (600 tests, 0 failures):
     - constant degree above ρ;
     - Σψ(1)² = d²[Q:B]|Q|;
     - normalized indicator Ind_{2^k}(ψ)/ψ(1) = (|X|d)^{-1} Σ_x ρ(x^{2^k}), for k≥2 and for k=1 on M.
2. **`t_replemma.g`: the representation lemma of H1.3.** Statement: no degree 4 and |X':R_2(X)|>8 imply that X/R_2 has a unique abelian maximal.
   - Tested all groups of order ≤128 with no degree-4 irreducible: 618 groups, 38 of them with gap >8.
   - Result: **0 failures**.
   - The largest |Q'| without an abelian maximal is exactly 8, so the bound 8 is sharp.
3. **`t_h12.g`, `t_h12_256.g`: H1.2 on actual isomorphic-kernel Case-2 markings.** Markings were built with the r2 amalgam parametrisation. This is a copy, `amalgam_h12.g`, with the Thm-B and central-D filters **removed**.
   - Kernels Y with an abelian maximal and |Y'|≥16, all orders ≤256.
   - Orders 32–128: 38 kernels, none admits the required C4/C2^2 kernel pair, so the test is vacuous there.
   - Order 256 (|P|=1024), exhaustive over SmallGroups: 88 kernels, 26 kernel pairs and 334 markings built (enumeration capped at 10 θ / 10 φ).
   - Result: **0 markings** in which the three overgroups agree in both degree multiset and element-order profile. 14 markings agree in degree multiset alone; none agrees in element-order profile alone.
   - So the test is not vacuous, and it is consistent with the proof: root counts do the work.
4. The FS profiles of `cand_h1weak.g` and its non-isomorphisms were reproduced via the `weak.g` rerun above. The formulas used by `FS` are validated by test 1.

## 3. Line-by-line notes

**Index-two formulas and the indicator transform (H1.1, part 1).** These are correct and standard (Clifford theory and Gallagher).
- The fixed case gives two extensions λ, λε. Both have indicator (ν+a)/2, since ε=−1 on the coset and the k≥1 power map sends x_vN to N or x_vN consistently with ε(g^{2^k})=1.
- a_{v,1} vanishes unless χ^v=χ̄. This follows by expanding |N|^{-1}Σ_{n}χ((xn)^2) as a twisted Frobenius–Schur sum.
- Twisted-algebra degree d·[Q:B]·√|B:R| and the D-level normalized indicator are fine (test 1).

**Maximal-subgroup descent (H1.1, part 2: f>8r^4 ⇒ witness of half order or Case 1).**
- Step 1: the commutator bounds |X'|≤k|B'||C'|, with ≤2|B'||C'| for two maximals. Correct.
- Step 2: the text says the "neither contains D" case gives f≤4r³. The correct bound from |D'|≤2r² and N=LD (factor 4) is **8r³**. This slip is harmless, because 8r³ ≤ 8r⁴ is all that is used.
- Steps 3–5: uniqueness of the low-derived maximal, characteristic E_v, the independent-lines bound (2r²)³/r², and Case 1 in step 5. All correct.
- Case 1 is excluded by the minimum-order argument, which is CONTEXT Thm 4.
- Corollary (new): no witness has a kernel with an abelian maximal subgroup, since r=1 and f≥16>8.
- Degree/indicator filtrations: the inclusions R_{qd,he}(X)∩Y ≤ R_{d,e}(Y) ≤ R_{d,e}(X), "no two consecutive flat steps", and existence of degree-2 characters in N and all G_v were all checked.

**H1.2 (abelian maximal, f≥16).**
- Q_g(x)=(x^g x)^k is a homomorphism on an abelian index-two subgroup and satisfies (gx)^n = g^n Q_g(x). Correct.
- Part I (D⊄L): the coset-equation argument is valid. The equal-fibre property of an affine solution set over V, the exclusion of the y-line, and the cyclicity of Q_d(A)/Q_d(T) all hold.
- Part II (D≤L): the free-proportion formula is valid. 1−1/f−1/g−1/h+2/j follows because pairwise fixed sets meet in the common fixed set.
- The case split h≥4 / h=1 / h=2 is correct. The n=2 contradiction via Φ(M) ≤ FD² holds. For n≥4 the identity Q_w=Q_t on L holds because k is even.
- No gap found. Test 3 is consistent with it on 334 nontrivial markings.

**H1.3 (no degree 4 ⇒ |N':R_2(N)|≤8).**
- Representation lemma: correct.
  - Every degree-2 irreducible of a 2-group has a sign self-twist.
  - Sign stabilizers are lines or planes, and pairwise intersecting families either share a line or lie in a 3-space. Checked by hand and by test 2, which also shows the bound is sharp.
- K,J ≤ D' and R_4(G_v)=J: correct. The K=J branch reduces to H1.1's corollary.
- K≠J branch: verified.
  - The module calculation with U, B, C is correct: inversion by the three involutions, the irredundant 3-cover lemma, and the nilpotence argument excluding (S−1)T≤B.
  - It gives f_0=h|C|≤8.
- Presentation is compressed ("nilpotence observation above" refers back two sections), but every step closes.

**H1.4 (computed bound |P|≥32768 when the kernels lack degree 4).** This is a long chain.
- Steps:
  - the [K:I]=2 proposition;
  - the residual-pattern theorem, which uses M'≠N' (CONTEXT r8 Thm 18);
  - the rank-6 vs rank-4 proposition, which gives |P|≥2048;
  - the path-form enumeration.
- I re-checked the first three. Two parts were verified only partially:
  - the injective-pairing step (the a_0 argument and the subsequent rank-six claim);
  - the reduction to binary path forms.
- The reduction details I checked:
  - Pfaffian pq_b+sr_b;
  - normalisation q_a=0 via a↦ae^α and t↦tz^β;
  - the q_0 = r+η(s+p) form;
  - the three adjacent-commutator paths.
- `pathforms.py` reproduces exactly. However, the modelling choices are not proved in the text, and I could not independently derive them:
  - the "both in / independent" dichotomy for u,v;
  - the two size equalities;
  - the lift of d;
  - the vanishing of the A-functionals on ε,u,v,d.
- The final lower bound |Z_0|≥64 therefore rests on an encoding that is plausible but not fully audited.
- The "size consequence" |P|≥65536 (K nonabelian) was not checked and is not listed as a claim.

**H1.5 (dead end).** Correct and reproduced. It refutes only the strengthened "equal kernel FS" variant, not H1 itself.

**H1.6.** Conjecture with no proof. The general case remains open.

## 4. Verdicts

| id | verdict | reason |
|---|---|---|
| H1.1 | minor | Correct. The descent theorem and its corollary (no witness kernel has an abelian maximal) are new. The index-two formulas are standard. One slip: 4r³ should be 8r³ in step 2, which is harmless. Formulas were validated on 41k+ cases. |
| H1.2 | accept | Proof checked in full, Parts I and II. It is new and stronger than the witness corollary, since no overgroup isomorphism is assumed. The amalgam test at \|P\|=1024 is consistent: 334 markings, 0 violations. |
| H1.3 | accept | The representation lemma and the K≠J module argument are correct. The lemma was verified on all no-degree-4 groups of order ≤128 and is sharp at 8. The presentation is dense but complete. |
| H1.4 | major | \|P\|≥2048 from the rank-6/4 proposition is essentially proved, modulo a partially verified injective pairing. The 32768 bound rests on a path-form encoding whose modelling assumptions are only sketched. The script reproduces, but the encoding is not independently verifiable from the text. |
| H1.5 | accept | Reproduced exactly: the FS profiles match, the overgroups and kernels are non-isomorphic, and the evaluator gives 10. It is a valid dead end for the strengthened variant only. |
| H1.6 | no_proof | Stated as a conjecture. |

**Overall verdict: accept** (H1.2, also H1.3). The new results do not solve the problem. They prove the global H1 idea only on the abelian-maximal family and the degree-four-gap family. The faithful general case is still open.


# Referee report on H2: "Force a shared socle line and close its isomorphism orbit"

Referee: adversarial, from a different model family than the author.
Author: gpt-6.3-astra.
Scripts and outputs: `cosci/c2/test2/referee/`.

**Overall verdict: accept.** The best new nontrivial claims are H2.3, H2.4 and H2.5, and all three are correct. They give genuine new necessary conditions, but they do not settle the problem.

## 1. Mechanical screen

**Re-runs of the author's scripts**
- `gen1/central.g` → `referee/rerun_central.out` reproduces `baseline.out` exactly: 2331 groups visited, 8 escaping-U markings, identical statistics.
- `test2/verify.g` (orders 16–128 plus the three order-512 direct-product controls) → `referee/rerun_verify.out` reproduces the report. At order 128 the counters are [2328, 80, 80, 44, 36, 8, 0, 0], with no assertion failures.
- The logs of `more.g`, `tail.g`, `sylow.g`, `faith.g`, `wbranch.g`, `even*.g` and `core.g` are consistent with the report's table. For example, order 256 shows 2041+1126+33 = 3200 visited and 907+216 = 1123 eligible.

**Evaluator.** The author proposes no candidate `.g` file. H2 is a disproof-direction strategy, and the only groups it cites are the already-scored controls `cand_128_1621`, `cand_256_53064` and `cand_stem`. So there was nothing new to score.

## 2. Independent referee tests

All runs were capped at ≤ 870 s wall time. No FAIL lines appeared in any run.

### A. Sylow-alignment descent (H2.3/H2.4)

Scripts: `testA_align.g`, `testA_lib.g` and `testA_256.g`.

Claim tested: let C be identity, P' or γ3. If ℓ = Ω1Z(P) ∩ C(P) has order 2, then every pair of isomorphic normal subgroups X ≅ Y with C(X) ≠ 1 satisfies X/ℓ ≅ Y/ℓ. Every pair is tested, not only witness-shaped pairs, which makes this a strictly stronger test than the claim needs.

| order | groups visited | eligible P | pair tests | cyclic-centre tests | higher-rank-R tests | failures |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 14 | 9 | 36 | 19 | 12 | 0 |
| 32 | 51 | 35 | 1631 | 681 | 567 | 0 |
| 64 | 262 | 169 | 25406 | 1742 | 22340 | 0 |
| 128 | 1674 (CPU cap) | 747 | 57630 | 11380 | 39169 | 0 |
| 256 (sample) | 678 | 222 | 60156 | 1714 | 57541 | 0 |

### B. Local identities (H2.1, H2.2, H2.5, H2.6)

Scripts: `testB_lib2.g` and its drivers. The enumeration is my own, independent of the author's code: it finds every marking through `GQuotients` onto C4 and C2². For each marking it tests:
- the H2.5 identities when [Φ(P):Φ(N)] = 2;
- the rank-one/S ≠ 0 and faithfulness-on-E conclusions when the index is ≥ 4;
- the H2.1 conclusions (escaping W, dim W/R = 2, a common order-2 image [W,G_v] inside R ∩ M' ∩ N');
- unequal exterior involution counts (H2.2);
- the H2.6 local statements when W escapes.

Results:
- Order 32: 400 case-2 markings. Order 64: 7632 case-2 markings, 64 of which meet the H2.5 hypotheses.
- Order 128, ids 1–1000: 13920 case-2 markings, 2916 with equal Φ-index 2, where every identity holds. The H2.5 hypothesis is met 4 times, and all 4 have faithful action on E. There are 8 escaping-U markings, all satisfying H2.1 with unequal involution counts as H2.2 predicts. There are 36 escaping-W markings, all with t moving U.
- Order 128, ids 1165–1664: 17248 case-2 markings, with no eligible H2.1/H2.5/H2.6 instances.
- No `FAIL` lines.

### C. The adjoining lemmas used in H2.7, and H2.limit

`testC_adjoin.g` checked two adjoining identities:
- γ3(K⟨s⟩) = γ3(K) whenever [s,K] ≤ Z(G);
- ℧2(K⟨s⟩) = ℧2(K) whenever s is an involution and [s,K] is central of exponent 2.

It covered all nonabelian groups of orders 32, 64 and 128: 2613 groups, 121,925 adjoin tests and 34,327 agemo tests, with 0 failures.

`testC_limit.g` covered SG(128,696). This group has |R| = 4 and six normal SG(32,22) subgroups, all containing R. Their quotients by R are SG(8,2) four times and SG(8,5) twice. This confirms H2.limit.

## 3. Line-by-line check

**H2.1 (accept).**
- R = U^t = W^V and Ω1Z(G_v) = W^v both follow from C_P(N) = Z(N).
- The fixed-space codimension is at most 1. Codimension 0 is impossible because u ∉ D, so it equals 1.
- T²u = [u,w] ≠ 1 gives rank ≥ 2. Two distinct fixed hyperplanes intersect in R, so dim W/R = 2.
- The three difference maps A_v have rank one and commute. They satisfy A_vA_{v'} = 0 and A_{v+v'} = A_v + A_{v'}, which forces a common image line L.
- L ≤ N' because [U,t] ≤ D. L ≤ M' because v ≠ y acts nontrivially on W∩D.
- The argument is correct. However, its hypothesis (escaping U) is vacuous for genuine witnesses by H2.5, which gives Z(M) ≤ D.

**H2.2 (accept).** N has c1(D) involutions in wD, and M has the same number in uD. Hence no other coset of D in M contains involutions. For the stabiliser direction v ≠ y of w, translation by w gives a bijection between the cosets m_vD and wm_vD. So G_v∖N has no involutions, while u ∈ G_y∖N is one, and the involution counts differ. The argument is correct, but H2.5 subsumes it.

**H2.3 (accept, new).**
- Choose isomorphisms aligned with a Sylow 2-subgroup of Aut(X_i).
- B(X)^Q lies in R, which uses R ≤ D (round 6).
- If |R| = 2, every aligned isomorphism fixes R, so the quotient by R is a smaller witness.
- Hence a minimum-order witness has noncyclic centre. This is not in CONTEXT.md.

**H2.4 (accept, new).** C(X) is normal and nontrivial, so it meets Z(P), and E_X ≠ 0. The fixed space F_X lies in R ∩ C(P) = ℓ, so the aligned isomorphisms fix ℓ and give descent. Consequences for a minimum witness: dim(Ω1Z(P) ∩ P') ≥ 2 and dim(Ω1Z(P) ∩ γ3(P)) ≥ 2. These are new and usable restrictions.

**H2.5 (accept, new; the strongest claim).**

*Index [Φ(P):Φ(N)] = 2.* Then A = Q∩D, P' ≤ A, Q/J is central, and J(P) = J⟨t⁴⟩. There are three cases:
- t⁴ ∈ J and J ≠ 1: descent by J.
- J = 1: P has class ≤ 2, contradicting class(P) ≥ 3 (round 8 Theorem 21).
- t⁴ ∉ J: descent by Ω1(Φ(·)).

Both descents preserve the hypotheses. So the index is ≥ 4.

*Faithfulness on E = DΦ(N)/Φ(N).* A minimal failure must have exterior involutions, since otherwise there is descent by Ω1(D). The identity Φ(G_v)/B = I_v then holds. S ≠ 0, since otherwise M/(M∩B) is elementary and A ≤ B. The rank-one argument then gives a contradiction.

*Corollaries.* C_P(D) ≤ N, C_M(D) = Z(D), and Z(M) ≤ D. CONTEXT had faithfulness only on N^ab and Z(M) ≤ D only in special families, so this is a real strengthening.

Every case-2 marking I tested satisfies the [Q:B] = 2 identities.

**H2.6 (minor).** The step "B(T(M)) ⊆ D would lie in I" uses T(M) ∩ D = T(D) without saying so. The fact is true: c1(M) = 2c1(D) forces involutions of M outside D, and |T(M)| = 2|T(D)|. Still, the step should be written out. The rest checks out:
- W^v = W ∩ D = R for all v;
- the injection V → R given by commutators with an escaping w;
- the centraliser-index count;
- the conditional descent via Φ(X').

**H2.7 (accept).**
- E_v = C_{G_v}(B(T(G_v))) is proved correctly.
- The preservation of γ3 and ℧2 under adjoining is correct, and I verified it mechanically (test C).
- The descent may legitimately use different functors on the kernels and on the overgroups, because only the two isomorphism classes need to correspond.
- The "more generally" variants also check out: C of class ≤ 2, and exponent dividing 4.

**H2.8 (trivial_or_known).** This is the standard fixed-point iteration for the largest subspace invariant under a finite set of linear maps.

**H2.limit (trivial_or_known).** This is already the SG(128,696) caution in CONTEXT.md: M/R ≅ C2³ but N/R ≅ C4×C2. My test reconfirms it.

**H2.tests (accept).** The author's runs were reproduced, and my independent enumeration agrees with them.

## 4. Assessment

H2 does not achieve its stated global goal: there is no common invariant line forced in general. What it does deliver is a clean package of new necessary conditions for a minimum counterexample:
- noncyclic Z(P);
- elementary central rank ≥ 2 inside P' and inside γ3(P);
- [Φ(P):Φ(N)] ≥ 4;
- faithful P/N action on DΦ(N)/Φ(N), so Z(M) ≤ D and C_P(D) ≤ N.

The escaping-U and escaping-W branches are closed or heavily restricted. The remaining open case is non-escaping W, where every elementary centre lies in D, together with rank(R ∩ P') ≥ 2.

Recommendation: add H2.3, H2.4 and H2.5 to CONTEXT.md as proved necessary conditions. When writing up H2.6, add the T(M) ∩ D = T(D) step.

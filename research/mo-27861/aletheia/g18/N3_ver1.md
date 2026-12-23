# N3 — independent verification (verifier 1)

**Verdict: correct.** I found no fatal or serious problems. All findings are cosmetic or small presentation fixes.

The scope covers every step of `N3_gen.md` §§1–6. I checked them by hand, re-derived the p=d=2 case split myself, and wrote an independent GAP implementation (`N3_ver1_lib.g`). It shares no code with the author's checks or the screener's harness.

## Independent computations

The library builds Y = T_Q(P) as a permutation group ⟨Δ(P), V⟩ acting on P-points and Q-points. It computes V = R(P) as the kernel of Stab_Aut(N) acting on P/N, and computes g and t from explicit matrices F ↦ M_U⁻¹ F M_S. For every case, any of these failures raises an Error:

- (c2) m ≤ t·p^g, t ≤ b, and t ≥ 1 when m > 0;
- (c3) |W| ≥ |Hom(Q,B)|·[V:M];
- (c4) [V:M] ≥ p^{g+m−t};
- (c5) |W| ≥ |Ω₁(B)∩Φ(Y)|^{d(Y)}·[V:V∩Z₂(Y)];
- (2) log|W| ≥ d(Q)·b + max(1, m−t+g), checked whenever W is a p-group and noncentral in X.

| run | family | cases | noncentral p-cases (test of (2)) | g>0 | m = t·p^g | result |
|---|---|---|---|---|---|---|
| a | controls; 16/8, 32/8, 81/27 | 106 | 50 | 46+ | 56 | pass |
| b | 64/8, ids 1–140 | 425 | 141 | 188 | 267 | pass |
| c | 64/8, ids 141–267 | 259 | 97 | 175 | 84 | pass |
| d | 243/27 (all), then 64/16 (ids 1–58, time limit) | 96 + 294 | 0 + 111 | 35/63 | 61/231 | pass |

The controls also passed: T_Q(Q) ≅ Q, and |V| for SmallGroup(32,27) matched a brute-force count. The case P = (32,6) agrees with the screener: Y = (64,202), m = 2, t = 2, g = 0. No inequality was tight in (c1), but the equality m = t·p^g occurs very often, including with g > 0. So the bound m ≤ t·p^g is sharp, and the screener's off-by-one mutant was rightly rejected.

Run e checked three supporting claims:

- **§6 lemma.** All 54 centreless K of orders 24, 40, 48, 56, 80, 96, 112, 160, 192, 224, 320, 384, 448 whose nilpotent quotient has a nonabelian Sylow-2 subgroup Q₂ satisfy |K| ≥ 9|Q₂|. There were no violations.
- **Census.** No complete group of non-prime-power order ≤ 127 has odd abelianization. The first one found is SmallGroup(168,43) (order 192 was not scanned). This is consistent with the bound |K| ≥ 128 used in §6.
- **Row A (§4).** I enumerated every subgroup H of U × GL(2,2) acting on E = Hom(F₂³ ⊃ line, F₂²). The 18 subgroups with (g,t) = (2,2) all match §4: the S-image is nontrivial, H is elementary abelian, no h ≠ 1 has (h−1)E ⊆ E^H, and some h has (h−1)E ⊄ E^H. The single flagged entry, (g,t) = (1,0), is an order-3 subgroup that `IsPGroup` admitted; it is not a 2-group, so it is outside the hypothesis.

## Findings

1. **(cosmetic) Predecessor count in §2.** The text says "every member has two predecessors", but the chain of inequalities r = b_prev, s ≥ d and D ≥ d+1 uses about four steps back. This is harmless because the sequence is periodic.
2. **(cosmetic/fixable) Row enumeration in `N3_check1`.** The enumeration takes the §2 restrictions for granted (D = 2 ⇒ s ≥ 4; s ≥ 2). The text should say so. I re-derived the remaining rows by hand and got exactly Rows A and B: (b,g,t) = (2,2,2) and (3,1,3), each with m = 6, (D,s) = (3,2), q = 10.
3. **(cosmetic) Computational dependencies in §6.** The census of complete K with odd abelianization (|K| ≥ 128) and the order lemma |K| ≥ 9|Q₂| rely on GAP. Both were re-checked independently here (run e).
4. **(cosmetic) Row B is not testable by machine.** The proof of §5 (presentation of X with ≤ 8192 words, then an order-3 element of R(X)) cannot be tested directly. I checked it by hand: L = JΔ_Y(EM) is central of order 2⁹, X/L ≅ Q × C₂, z = [a,b₀] is a central involution outside L, and an order-3 map on a 2-dimensional complement fixes the ≤ 5-dimensional span of the relation values. This holds for |Q| = 8, which is the only case the claim uses.
5. **(cosmetic) Limits of the screen.** The kernel bound had slack ≥ 3 in every tested case, and central W was not tested. So the screen does not discriminate those two parts. The proof handles them anyway: noncentrality is used only through W ≠ J, and the kernel bound is proved, not estimated.
6. **(note) Periodic-tower bounds have no small examples.** The bounds 147,456 / p^{2d²+1} / 2^10 / 2^11 and the bound 118,098 apply only to periodic towers, which have no small examples. Their proofs reduce to the local inequality (2), which was tested in 399 noncentral cases, and to the §6 case analysis, which I checked by hand: odd p gives ≥ 1,062,882; p = 2 gives min(72·2¹¹, 144·2¹⁰) = 147,456; the nonconstant mixed cases give ≥ 157,464; and the ordinary odd case gives 6·3⁹ = 118,098, which is the minimum.

The fatal list is empty.

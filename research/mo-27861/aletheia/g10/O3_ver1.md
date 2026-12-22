# O3 — verifier report 1 (independent)

Target: `O3_gen.md` (prime-centre 2-cycles: one prime p, pointwise-fixed centres, no C_p direct factor,
shapes (Out orders) = (p,p) or (1,p^2) with the listed extra constraints; no such pair with either member of order <= 511).

**Verdict: fixable.** The theorem is true as stated. Every mathematical step checks out, but two steps are asserted
rather than proved (findings 1–2). Both are one-line repairs. All computations reproduce independently, including an
unfiltered re-run that does not use any of the generator's filters.

## Proof audit (step by step)

- (F1)–(F4): correct. Restriction Aut_c(G) -> Aut(Z(G)) is a homomorphism with kernel Aut_{c,Z}(G). The isomorphism
  Aut_{c,Z}(G) = Hom(G/G'Z, Z) is correct. Composition: alpha_{f2}(alpha_{f1}(g)) = g f2(g) f1(g), because f1(g) is central
  and fixed. See finding 6 for the bijectivity wording.
- §1 (q = r): correct. A subgroup of prime order r meets the elementary abelian q-kernel trivially or lies inside it, and
  q | r-1 together with r | q-1 is impossible. The case q = 2 is covered (r | 1 is impossible).
- §2 (Aut fixes Z pointwise): correct. The image of Aut(K) in Aut(Z(K)) = C_{p-1} is a quotient of Out(K), which is a
  p-group, so it is trivial. Aut_c(K) is the kernel of Aut(K) -> Aut(K/Z(K)), so it is normal.
- §3 (Z not a direct factor): correct in substance. Odd p: p(p-1) | |Out K| contradicts |Out K| in {1,p,p^2}. For p = 2:
  the Out = 2 case gives Aut K = Inn K x <sigma>, isomorphic to K, so it is excluded by K not isomorphic to L. I checked
  that sigma is central and not inner. The Out = 4 case is excluded by §4 (Hom(K,C2) = C2), and §4 does not depend on §3.
  This is the only place where K not isomorphic to L is used. It is used correctly: the fixed points S4xC2, S5xC2,
  F42xC2 and F20xC2 are exactly this situation (checked below).
- §4 (shape (1,p^2)): correct. With Out K = 1 we have Aut K = Inn K, and Z(Inn K) = Aut_c(K) ∩ Inn K = Aut_c(K) =
  Aut_{c,Z}(K) = V_K, so V_K = C_p. Then Hom(L,C_p) = C_p, and V_L = C_p forces Z(L) <= N. The nilpotence exclusion
  (Gaschütz plus abelian/cyclic cases) is correct.
- §5: only restates constraints. It is correct, given finding 2.
- §6: the case split is exhaustive (Out(G) in {1,p,p^2} for the member G of order <= 511). Only the (p^2, p|G| > 511) gap
  needs computation. The filters used (|Z(Aut G)| = p, and exactly one normal subgroup of index p, i.e. p-rank of G/G' = 1)
  are valid necessary conditions from §§2,4.

## Findings

1. **(fixable) §3: only one direction of the automorphism parametrisation is proved.** It shows that every triple
   (beta, f, lambda) gives an automorphism of H x C_p. The count |Aut K| = |Aut H|·|Hom(H,C_p)|·(p-1) also needs the
   converse: every automorphism has this form. Repair: an automorphism preserves Z(K) = 1 x C_p, so it maps (1,z) to
   (1,lambda(z)). It induces an automorphism beta of K/Z(K) = H, and (h,1) maps to (beta(h), f(h)) with f a homomorphism.
   (GAP confirms the formula on 14 (H,p) pairs: see `O3_ver1_lemmas.out`, lines SEC3.)
2. **(fixable) §4 and §5 cite §2 for "Z(Aut K) is the Out(K)-fixed subspace of V_K", but §2 does not prove this.**
   Repair: by §2, every gamma in Aut(K) fixes Z pointwise, so gamma alpha_f gamma^{-1} = alpha_{f∘gamma^{-1}}. Since
   Aut_c = C_{Aut}(Inn), we get Z(Aut K) = C_{Aut_c(K)}(Aut K) = V_K^{Out K}. In §4 the shorter argument above
   (Aut = Inn) suffices. I tested the identity |Z(Aut G)| = |Hom(G/M, C_p)|, where M = <G', Z, gamma(g)g^{-1}>, by brute
   force on all 284 non-cyclic groups of order <= 150 (excluding 64 and 128) that have prime centre and pointwise-fixed
   centre. There were 0 failures.
3. **(fixable, documentation) The gap list is pre-filtered and its extraction is not reproducible.** The text says
   `O3_gap_ids.txt` lists the groups with |Aut| = p|G| > 511 (841 rows). In fact it silently omits the rows whose census
   flag `zAut = 0`. My independent extraction from `search/out/ag_*.txt` (`O3_ver1_extract.py`) gives 555 rows with
   |G| <= 511. The generator's list has 539. All 16 missing rows have zAut = 0: (186,2), (192,1022), (192,1024), (220,8),
   (240,190), (258,2), (288,859), (310,2), (320,1012), (384,5869), (406,2), (468,29), (480,1190), (504,74), (504,158),
   (504,163). Five of them have |Z| = p (hence 164 vs 159 prime-centre hits). Dropping them is legitimate, because
   |Z(Aut G)| = p is necessary. My unfiltered run (item 7) covers them anyway. No extraction script is provided, and one
   should be added.
4. **(cosmetic) "K is non-nilpotent of class at least 3" is vacuous for a non-nilpotent group.** What §4 proves is
   Z_2(K) > Z(K), i.e. Z(K/Z(K)) = C_p. That is the statement that should be in the theorem. It agrees with the A3 lemma
   in LEARNINGS.
5. **(cosmetic) `O3_check4.g` labels and checks.** It prints |Aut(C2)| under the label "|Out|". Its "Q8 |Out|>1" test is
   `Size(A) > 4`, which is fine but not a genuine Out computation. Neither affects the theorem.
6. **(cosmetic) F3: "bijective because its restriction to Z(G) is the identity".** The precise reason: if g f(g) = 1, then
   g is in Z, so f(g) = 1 and g = 1.
7. **(no issue) Computations reproduce independently.**
   - `analyze.py` on the census: R = 511, no nontrivial cycles, and the 10 stable groups as listed. There is no `big` row
     with |G| <= 511 and |Aut| <= 511, so F7 is sound.
   - (336,210) is the only census group of order <= 511 with |G|/|Aut| prime.
   - `O3_ver1_recheck{0,1}.g` (computed with a different route: Aut(G) is converted to a pc group when it is solvable, and
     p-ranks are taken from AbelianInvariants rather than GQuotients). Over all 555 rows: 391 have |Z| != p. The 164 with
     |Z| = p give **no** Aut(G) mismatch with the census. Exactly 46 have |Z(Aut)| = p, and exactly 27 of those have
     p-rank(G/G') = 1. That is the same list of 27, with the same |Aut(Aut G)| values as `O3_check3.out`.
   - **Unfiltered counter-check:** for all 164 prime-centre rows, |Aut(Aut G)| != |G|. So no prime-centre 2-cycle has a
     member of order <= 511, even without using §§2–4.
8. **(no issue) Brute-force tests of the lemmas, orders 1..150 (excluding 64 and 128):**
   - T1, |Aut_{c,Z}(G)| = p^{rank_p(G/G'Z)}: 352 groups, 0 failures.
   - T2, |Z(Aut G)| prime ⇒ it equals p or divides p-1: 191 groups, 0 failures.
   - T3, the fixed-subspace identity: 284 groups, 0 failures.
   - Fixed points: all 10 known stable groups with centre have |Z| = |Out| = 2. D8 is the only one whose centre is not a
     direct factor. The others (e.g. S4xC2) show that §3's exclusion genuinely needs K not isomorphic to L.
   - H complete with Hom(H,C2) = C2 (S4, S5, F42, F20) gives Aut(H x C2) isomorphic to H x C2, as §3 claims
     (`O3_ver1_complete.out`).
   - The first lemma run terminated early in its final S6 sanity line. The rerun completed.

## Novelty

The result is not in the background list. The background has ∏|Out| = ∏|Z|, the Z(K) = C2 lift lemma, and an
unverified round-3 note ("|Z| = |Out| = 2 at both members ⇒ fixed point"), which O3 neither uses nor contradicts. The
reduction is elementary but new to the journal. The computation strengthens F7 for prime-centre 2-cycles from "all
members <= 511" to "some member <= 511".

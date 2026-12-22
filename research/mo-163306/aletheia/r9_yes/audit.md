# Audit of review_2.md (r9 YES)

Model: grok-4.7

Independent sceptic check of the three load-bearing claims that `review_2.md` stamps as proved: Lemma 1a, Theorem 5, and Corollary 6 of `draft_2.md`. Each was re-derived from the draft and the cited scripts. GAP 4.16.1 spot-checks are in `audit_spot.g` and `audit_row.g`. No GAP process that this audit did not launch was stopped. MO 163306 is not solved.

## Verdict on the review

**minor.** The three stamped claims stand, with the scopes already in the draft. The review did not miss a counterexample. It did omit several justifications and one citation hazard, recorded below. The review's own `no_proof` of the MO question is correct: best score remains 87.14, not a witness.

## 1. Lemma 1a (stands)

**Claim.** For \(r\notin D\), \(s_M(r)\in\{s_D(r),2s_D(r)\}\). Hence \(L\le T_M\le U\). For \(N=D\langle z\rangle\), \(T_N\) is exactly the orbit count under the lift action and does not depend on \(z^4\). An isomorphism \(M\cong N\) forces \(T_M=T_N\) without preserving \(D\).

**Re-derivation.** \(C_M(r)D/D\) contains the nontrivial coset \(rD\) and sits in \(M/D\cong C_2^2\), so its order is 2 or 4. Class size is the index of the centralizer, so the \(D\)-class size is multiplied by 1 or 2 and by nothing else. On a coset \(gD\), the identity \(h^{-1}(gw)h=g\cdot(g^{-1}h^{-1}g)wh\) is conjugation by \(h\in D\), an affine action of \(D\) on the coset; the draft's `tails.g` implements that action. For \(N\), the cyclic generator only rotates the four cosets and acts on \(D\) by the recorded automorphism, so closing \(D\)-orbits under that rotation gives the true conjugacy sizes. The relation \(z^4\in D\) is not used.

**Spot-check.** `audit_spot.g`, CPU well under the cap, `ALLDONE`. On every SmallGroup of order 16 (14 IDs) and 32 (51 IDs), and on IDs 1–80 of order 64: 0 failures of the bound \(s_D\le s_X\le 2s_D\) and of the Lemma 1 formulas for \(\Phi\) and derived subgroups, checked against `Centralizer` and `ConjugacyClasses`, not against the generator's permutations. This is a smaller range than the review's 365 groups (orders 16–128). It agrees with that screen; it does not replace it.

## 2. Theorem 5 (stands, computer-assisted, same outer action)

**Claim.** In the standard moved F1/F2 family at \(|D|=256\), ranks 4–5, non-elementary \(D/D'\), every same-outer-action extension with the two abelianization types has \(T_N(j)\notin[L(j),U(j)]\) on each of the 2278 late rows. No such extension gives \(M\cong N\).

**Re-derivation of the parts the review did not write out.**

- **`legal()` is exhaustive for the rank filter.** Lemma 2 needs \(\dim(B+\langle\bar d\rangle)=\dim U+1\) with \(\bar d\in U\). Hence \(\dim B\in\{\dim U,\dim U+1\}\). A subspace strictly smaller than \(U\) cannot occur. The draft's alternative \(|B|=2|U|\) or \(|B|=|U|\) with \(X^2E\not\subseteq B\) is exactly that dichotomy. The review asserts coverage and does not give this dimension count.
- **Abelianization separator.** For \(N=D\langle z\rangle\), \(z^4=d\), and \(k\) a power of two,
  \[
  |N^{ab}:(N^{ab})^k|=\min(k,4)\cdot|D|/\lvert\langle N',D^k,d^{\max(1,k/4)}\rangle\rvert.
  \]
  GAP's `/` is rational and \(\max(1,k/4)\) stays integral on the power-of-two loop, so the script's integer arithmetic matches. For the standard \(M\) with \(x^2=d\), \(y^2=1\), \([x,y]=1\) and \(k\) even, the second independent lift contributes an extra factor 2 and the prefactor is 4, which is \(\min(k,2)^{4/2}\) in the draft's formula. An arbitrary complement with \(M/D\cong C_2^2\) need not satisfy \(y^2=1\) and \([x,y]=1\); the formula is for the standard relations, which is what Theorem 5 uses.
- **Centre separator.** If every coset outside \(D\) moves \(E/U\), then \(Z(M)=Z(D)\) fixed by the outside lifts. That fixed subgroup is unchanged by central twists (Lemma 3). So the 4912+9922=14834 rows rejected at separator 6 need not be tail-tested. The review states that \(Z(M)\) is the fixed subgroup, but does not record that those rows were not passed to `Tails9`.
- **Census arithmetic.** Stage columns sum to 60074 and 122172. Tail bins \(968+24+696+194+36+360=2278=724+1554\). \(\alpha^{4}\) inner and \(k\le 64\) give \(\alpha^{256}=1\). Distinct cyclic orders force each layer of the characteristic flag on \(E\) to have dimension 1, so the image in \(\mathrm{Aut}(E)\) is a 2-group; the `bases.g` prefilter is safe. Sylow-3 class representatives may repeat, which only over-includes.

**Spot-checks.**

- Case-2 pairs: the \(N\)-side formula matched `AbelianInvariants` on all 51 groups of order 32 and on IDs 1–40 of order 64, 0 failures. The \(M\)-side formula matched whenever a basis with \(y^2=1\) and \([x,y]=1\) existed, 0 failures. An earlier 56-fail run used arbitrary \(C_2^2\) complements and is discarded.
- Distinct cyclic orders: 0 odd-order \(\mathrm{Aut}\) through order 64.
- Official `Tails9` on saved row id 6733 (`audit_row.g`, 1 ID, CPU 31): first separation at index 2, threshold 4, triple \([960,896,960]\). Head vectors \(L=[960,960,192,0]\), \(T_N=[960,896,512,0]\), \(U=[960,960,960,0]\). This matches `tailsA.out` and the draft's first histogram row. One row is not the census.

**Discarded false alarm.** A first recomputation in `audit_spot.g` (`RowCheck2`) printed 9 of 9 saved rows as "not separated". That predicate has the wrong quantifier (`ForAny` of "inside the interval"), and its own orbit code is wrong: it reported \(L_1=1008\) for id 6733, while `Tails9` reports \(960\). The printed triples already separate. Do not cite those 9 lines.

Theorem 5 remains conditional on SmallGroups, GAP automorphism and conjugacy code, and on the unre-rerun census drivers. The review reran the tail scripts and `audit.py`, not `census*` / `outer*` / `late*`. That limitation is already in the review and is not a refutation.

## 3. Corollary 6 (stands, conditional, standard moved F1/F2 only)

**Claim.** A standard moved F1/F2 witness needs \(|D|\ge512\), hence \(|P|\ge8192\).

**Case split, each step cited.**

- \(|D|\ge128\): Lemma 2 and round 6's \(|F|\ge16\).
- \(|D|=128\): round 8 YES §4. Not rerun here or in `review_2.md`.
- Abelian bases and \(d(D)\le3\) at order 256: round 8 Lemmas 3 and 5.
- Elementary ranks 4–5: round 8 Lemmas 4 and 5b, plus the coset correction in `r8_yes/audit.md` §3 (square images in \(\{d,u_b\}\) and \(\{d,u_b+u_c\}\), both missing \(\langle u_c,u_b+d\rangle\)).
- Ranks \(\ge6\): round 8 §4, IDs 55626–56091, which that draft identifies as all rank-6 and rank-7 groups, not only elementary ones (`info256.out`: rank 6 is 55626–56081, rank 7 is 56082–56091, 56092 is elementary abelian of rank 8). `Tight8` adds \(d\notin\Phi(D)\) and \(\dim T\ge3\) only when \(Y\) is elementary; it does not drop non-elementary groups from the ID range. Those high-rank drivers were not rerun in this round.
- What remains is exactly Theorem 5.

**Citation hazard the review did not flag.** `CONTEXT.md` says that at \(|D|=256\) "only ranks \(\ge6\) with elementary \(Y\)" were excluded. That sentence is narrower than round 8 §4 and must not be used to open a hole in Corollary 6. The r8 open paragraph is the non-elementary ranks 4–5, which Theorem 5 now closes for same-outer-action twists of the reference rows.

Corollary 6 does not cover twists that change the outer action, rank-\(\ge6\) twists, or actions outside the enumerated reference rows. The draft already says the corollary does not extend the earlier exclusions to twisted kernels.

## Verifier misses

1. `legal()` exhaustiveness is asserted, not derived. The dimension count above closes it.
2. The 14834 centre-only rows are covered by the fixed-subgroup argument, but the review never says they were not tail-tested, and neither review nor this audit compared `cen()` with `Centre()` on an order-256 build.
3. The abelianization formula is accepted, not re-derived. The derivation and the small Case-2 check above support it for the standard relations only.
4. Corollary 6 inherits the round-8 \(|D|=128\) and rank-\(\ge6\) scans. This review did not rerun them. Label the corollary computer-assisted with a single earlier reproduction, as the review already asks, and add those two scans to the unre-rerun list.
5. `CONTEXT.md`'s elementary-only sentence is not a counterexample to the rank-\(\ge6\) citation. Future rounds should cite r8 §4, not that sentence.
6. The review's own order-256 lemma script was killed by its wall-clock cap. The one-row `Tails9` check here confirms the published triple for id 6733 only.

No miss found overturns a stamped claim. The lower-central convention on draft line 156 (including \(|N|\)) is cosmetic, as the review says.

## What is not proved

No witness. No disproof of MO 163306. Open: \(|D|\ge512\); outer actions not among the reference rows; twists of the rank-\(\ge6\) actions; any construction whose \(M/D\) relations are not the standard ones used by `ab()`.

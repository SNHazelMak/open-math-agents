# L4 — leaf_O4_equalMixed: informal mathematics (draft)

**Status: REDUCED, NOT CLOSED.** I found no uniform contradiction. The leaf has
an exhaustive 2×2 split (A1, A2, B1, B2), each half of which can be stated in
Lean. Sub-branch A1 is reduced to an explicit bilinear-algebra configuration,
recorded as Theorem A1. None of the four sub-branches is closed. Every lemma
below uses only the accepted facts of L2/leaf_O4_draft.md §1–2, as corrected by
the L2 and L3 reviews. None uses anything on the do-not-cite list (H8.4, C8,
CJ1, H4.3, H1.4, r12 lemmas, lift-independence of raw squares).

## 0. Hypotheses (Skeleton, `leaf_O4_equalMixed`)

`w : Witness P`, `Branch 1 1`, `b = 1`, `HM ⊔ N = ⊤`, `s = 1`, and
`equalMixed w`. The last unfolds to:

- equal weight: m(⊤) = m(D);
- 4 ≤ e;
- imageN = 4, i.e. j = 4 and N/D ≅ C4;
- 4 ≤ a;
- fixedRestriction: C_C(F) = I·W, and C_B(L) = I·U because j = 4.

Notation (as in L2/L3):

| Symbol | Meaning |
|---|---|
| H = H_M, J = H_N | the two centralizer subgroups |
| B = K_M = Z(H), C = K_N = Z(J) | their centres |
| F = H∩D, L = J∩D | traces on D |
| X = H∩J = H_D | common part; [F:X] = [L:X] = a |
| I = B∩C | common centre part |
| U = Ω1Z(M) = ⟨R,u⟩, W = Ω1Z(N) = ⟨R,w⟩ | [U:R] = [W:R] = 2 |
| R = Ω1Z(P) | |
| t ∈ J | tD generates N/D |
| q | q = [H:X] = [J:X] = [B:I] = [C:I] = 4a |
| e | e = [M:H] = [D:F] |
| P | P = MJ = HN, \|P\| = 16·e·a·\|X\| |

Accepted facts:

- C_P(B) = H, C_P(H) = B, C_P(C) = J, C_P(J) = C, C_P(X) = BC.
- For a > 1: Z(M) = U, Z(N) = W, Z(P) = Z(G_v) = R.
- Fixed-index rule: M∖H fixes a subgroup of index ≥ 4 on B; N∖J and G_v∖J fix a subgroup of index ≥ 4 on C.
- The L3 review notes that for j = 4, U ∩ I = R (Lemma-1 of equalEven fails).

## 1. New general lemmas (any j = 4, equal weight, B ≤ D)

**Lemma 1 (U, W lie in X).**

1. C ≤ D ≤ M and U ≤ Z(M), so C centralizes U.
2. Hence U ≤ C_P(C) = J.
3. Also U ≤ B ≤ H, so U ≤ T₀ := B∩J ≤ X.
4. Symmetrically, W ≤ C ≤ D ≤ N. Moreover BC is abelian (it is K_D), so W centralizes B, and W ≤ C_P(B) = H. Hence W ≤ S₀ := C∩H ≤ X.

**Lemma 2 (CD-lattice bookkeeping).** C(P) is closed under products and
meets, A ↦ C_P(A) is an order-reversing involution on it, and C_P of an
inclusion has the same index as the inclusion (GAP-screened, §6 T1). The
following are all members: H, J, B, C, X = H∩J, BC = C_P(X), HC, JB,
T₀ = C_P(HC) = B∩J and S₀ = C_P(JB) = C∩H. Consequently:

- κ := [B:T₀] = [JB:J] = [HC:H] = [C:S₀].
- [T₀:I] = [S₀:I] = 4a/κ.
- T₀ ≥ I·U, S₀ ≥ I·W, and [IU:I] = 2 because U∩I = R. So κ ≤ 2a.

**Lemma 3 (centralizers of F, L, FL).**

- C_P(F) = C_P(H∩D) ⊇ B·W, and C_P(L) ⊇ C·U.
- fixedRestriction together with the CD-duality applied inside D gives equality, each of weight m/2.
- C_P(FL) = C_P(F) ∩ C_P(L) = (BW)∩(CU) = I·U·W, and [IUW:I] = 4.
- D ∩ HJ = FL. Hence C_D(I) ⊇ FL, and C_D(I) = FL because C_P(I) = HJ (I = C_P(HJ)).
- Corollary: if D > FL then D does not centralize I.

**Lemma 4 (the weight test for K = M⟨t²⟩).**

- t² centralizes U: [u,t] = z ∈ R ≤ Z(P), so [u,t²] = z² = 1 because R is elementary.
- Hence C_P(K) = U.
- Comparing m(K) with m(P) = m(D) gives [I:R] ≥ e/a, with equality iff K ∈ C(P), iff H_P = P. (This is the corrected weight test of the L3 review.)
- Also C_P(G_v) = R and C_P(w) = N.

## 2. Exhaustive split

All four predicates are statements about cdK/cdH subgroups and indices, so
each can be stated in Lean.

| Branch | Predicate | Consequences |
|---|---|---|
| (A) | a = e | Equivalently D = F·L, P = H·J, I = R, Z(D) = U·W, and K ∈ C(P) |
| (B) | a < e | Equivalently D > FL, [I:R] ≥ e/a ≥ 2, and D does not centralize I |
| (·1) | T₀ = I·U, i.e. κ = 2a | Equivalent to S₀ = I·W by Lemma 2 |
| (·2) | T₀ > I·U, i.e. κ < 2a | |

Sub-branches: **A1, A2, B1, B2**. Suggested Lean names:
`leaf_O4_equalMixed_A1`, `_A2`, `_B1`, `_B2`, with these extra hypotheses:

- `a = e` or `a < e` (note e is a multiple of a);
- `HM.cdK ⊓ HN = I ⊔ U`, or `<`.

## 3. Theorem A1 (structure, proved): a = e and T₀ = IU = U

Here I = R, so T₀ = U and S₀ = W.

**(i) J/X is abelian.**

1. [B,J] ≤ B∩J = T₀ = U, because B ⊴ P and J ⊴ P.
2. [U,J] = ⟨z⟩.
3. By the three-step operator lemma (GAP §6 T2), J' acts on B with image in ⟨z⟩, so its fixed subgroup on B has index ≤ 2.
4. Elements of L∖X must fix index ≥ 4 on B (fixed-index rule, restricted to D∖H; L ⊄ H).
5. Hence J' ≤ X.

**(ii) The action of L and t on B.**

- Every ℓ ∈ L acts as 1 + α_ℓ with α_ℓ(B) ≤ U and α_ℓ(U) = 1 (L ≤ D centralizes U).
- Commuting with t gives [B,L] ≤ R. So P acts trivially on B/U, and 2B ≤ R (squares).
- B/R is elementary abelian of rank n = k + 2, where a = 2^k.

**(iii) The action of t.**

- t acts as 1 + τ, where τ: B → U and τ(U) = ⟨z⟩.
- t² acts as τ² (GAP §6 T4 identity [b,t²] = [b,t,t]). τ² ≠ 0, otherwise t² ∈ C_P(B) ∩ J = X, contradicting tD of order 4. Its image is ⟨z⟩.
- t⁴ ∈ X, so J/X ≅ C4 × C2^k.
- H⟨t²⟩ ∈ C(P), with [B : C_B(t²)] = 2.

**(iv) C side.**

- For h ∈ H∖F, η = h − 1 maps C into S₀ = W with η(W) = ⟨z_v⟩.
- h² acts by η², whose fixed subgroup has index ≤ 2. The fixed-index rule (N∖J, G_v∖J) forces h² ∈ X, so η² = 0 and [C,h] ≤ R.
- Then [C,F] ≤ R, so [C,P] = [C,H] ≤ R and C ≤ Z₂(P).
- In contrast, B ⊄ Z₂(P), by (iii).

**(v) Residual configuration.**

H/X is elementary abelian of rank n = k + 2, and the commutator pairing
β: H/X × C/R → R satisfies:

- β is bilinear and nondegenerate in the first variable;
- every nonzero h ∈ H/X has rank ≥ 2 (fixed-index rule);
- dim A + dim ann(A) ≤ n for every subspace A (weight);
- F/X annihilates W/R;
- the dual pairing L/X × B/R → R has the same rank profile (CD duality H ↔ J);
- [B,M] ≤ R ≤ Z(M), [C,N] ≤ R, and [C,G_v] ⊆ R = Z(G_v).

This is a consistent linear configuration; I found no contradiction from
counting alone. The one asymmetry is Φ(H) ≤ X while t² ∈ J∖X with
t² acting nontrivially on B. X is not iso-invariant, so this does not yet give
a descent.

**Open residual A1 (precise).** Show that the configuration in (i)–(v) admits
no witness. The candidate route is to show that ⟨t²⟩X·H is a CD member
distinct from H whose existence contradicts the minimality of H_M within M
(the M-side optimal choice). This is not proved.

## 4. A2, B1, B2

Only Lemmas 1–4 apply. In particular:

- In (B), D does not centralize I, and Z(D) = C_I(D)·U·W.
- The L2 a = 2 exclusion used [B : IU] = 4. Here [B:IU] = 2a ≥ 8, so it does not extend.

All three remain open.

## 5. Failed descent rules (tried, none gives a smaller witness)

None of these rules cut out a common nontrivial subgroup that is
iso-invariant and smaller in every direction:

- [K_Y, Y] for Y ∈ {M, N, G_v};
- Z(Y) ∩ K_Y;
- ⟨squares of Y⟩ ∩ K_Y;
- Z₂(P) ∩ B, and Z₂(P) ∩ C (in A1: C ≤ Z₂(P), but B ⊄ Z₂(P));
- C_B(Y').

## 6. GAP screen (`L4/leaf_O4_equalMixed_check.g`)

The script covers all non-abelian groups of order 16 and 32, plus every fifth
group of order 64 (T1 for orders 16 and 32 only). It runs three tests:

- **T1:** C(P) is closed under joins, C_P(A1A2) = C_P(A1) ∩ C_P(A2), and indices are preserved under C_P.
- **T2:** for A abelian normal with [A,P,P,P] = 1, [A,P'] ≤ [A,P,P] and [A,P,P'] = 1.
- **T4:** if [A,y] ≤ E with E elementary, [E,y] ≤ Z(P) and [A²,y] = 1, then [a,y²] = [a,y,y].

Results: **0 failures** in all three tests (T1: 10653 pairs; T2: 2310 normal
abelian A; T4: 192172 (a,y) instances).

## 7. Transfer to sibling leaves

- Lemmas 1–4 transfer to every j = 4 equal-weight setting with B ≤ D.
- The strict leaves (strictMixed / strictEven) have B ⊄ D (BD = M), so U ≤ X and T₀ ≤ X fail as stated. The A1 analysis does not transfer directly.
- equalEven (j = 2) has U ≤ I instead of U∩I = R, so the A/B split degenerates differently: (A) gives I ⊇ U, and Lemma 4 reads [I:U] ≥ e/a.

# leaf_O5 — plane transport at r = 1 (L3 draft, maths)

**Status: NOT closed.**
- Split exhaustively into O5a, O5b and O5c (closed below) and a residual O5d.
- O5d has two open sub-branches, O5d-1 and O5d-2.
- This is the r = 1 analogue of the L2 split O1a–O1d (`L2/leaf_O1_draft.md`, review `L2/leaf_O1_review.md`). The review corrections are applied:
  - lifts m_v ∈ (H_M ∩ G_v) ∖ D;
  - no unqualified level-one inequality.

Lean statement (Skeleton.lean ~5814):

```
theorem leaf_O5 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 1)
    (plane : w.HM ⊔ w.N = ⊤) (hs : 2 ≤ w.s) (middle : w.imageN = 2) : False
```

## 0. Faithfulness

The hypotheses unpack as follows:
- Branch 1 1: Safe (minimal witness, MN = P, W ≤ D), `moving` (H_M ≰ D), and r = d = 1.
- b = 1.
- `plane`: H_M N = P.
- s ≥ 2.
- `middle`: [H_N D : D] = 2.

Notation is as in CASETREE.md and `L2/leaf_O1_draft.md` §1:
- f : M → N is the witness isomorphism.
- U = Ω₁Z(M), W = Ω₁Z(N), R = Ω₁Z(P), S = Ω₁Z(D).
- 𝒞(X) is the CD lattice; H_X is its top and K_X its bottom (iso-invariant rules).
- t ∈ N generates N/D ≅ C₄.
- G_v (v = 1, 2, 3) are the three maximal subgroups of P containing N, and H_v = M ∩ G_v.

Only two closure mechanisms are used: F13 (Descent, CONTEXT "Lemma 10": the *same* iso-invariant rule cuts out J in M, N and every G_v) and Lemma O5a below.
- Nothing on the CONTEXT.md do-not-cite lists is used.
- The unreviewed `L2/leaf_O1_yes.md` is not used.

## 1. Structure of O5 (c4/test1 H2.3, H2.6 with r = d = 1, b = 1, s = 2, q = 4)

These items are used as in O1 §1 items 1–8, which the L2 review checked:

1. m(D) = m(M) = m(N) = m(G_v) = m(P). Also K_{G_v} = K_N and H_{G_v} = H_N.
2. A = H_D and C = K_D, with C elementary abelian, A = C_M(C) = C_N(C), and [D : A] ≥ 4.
   - In particular, **C is not central in D**.
3. H_M ∩ D = A and M = D·H_M, with M/A = D/A × H_M/A and H_M/A ≅ C₂².
4. C = K_M S = K_M K_N, and [C : K_M] = [C : K_N] = 4, with S ≤ K_N. Put I = K_M ∩ K_N; then U ≤ I.
5. L = H_N ∩ D with [L : A] = 2, and H_N D = D⟨t²⟩. (So t ∉ H_N D.)
6. [C, H_M] ≤ R and [C, H_N] ≤ I.
7. K_M = C_M(H_M), so every m_v ∈ H_M centralizes K_M ⊇ I.
8. K_M, K_N, I and S are normal in P, as characteristic subgroups of normal subgroups or intersections of these.

**r = 1 corrections relative to O1.** These are the places where the O1 text does not transfer verbatim.

9. dim U = dim W = dim R + 1 (r = 1 and f), and U ∩ W = R. So dim UW = dim R + 2.
   - s = 2 gives [S : U] = 4, so dim S = dim R + 3 and **S ⊋ UW** with [S : UW] = 2. (In O1, S = UW.)
10. S ∩ K_M = U and W ∩ K_M = R.
    - [S : S ∩ K_M] = [SK_M : K_M] = [C : K_M] = 4, and U ≤ S ∩ K_M with [S : U] = 4.
    - W ∩ K_M = W ∩ (S ∩ K_M) = W ∩ U = R.
11. **K_N = I·S** (not IW as in O1). We have S ≤ K_N, so IS ≤ K_N. Also [IS : I] = [S : S ∩ I] = [S : S ∩ K_M] = 4 = [K_M K_N : K_M] = [K_N : I].
12. [S, N] = [S, t]: S ≤ Z(D), N = D⟨t⟩, and S ⊴ P. Write φ_τ(S) := [S, t].
    - Likewise [S, m_v] =: φ_v(S), which depends only on v, since H_v = D⟨m_v⟩ and D centralizes S.
    - Both are subgroups of R. This is H2.6 input: (e − 1)S ≤ R for every e ∈ P.
    - H2.6 gives dim φ_τ(S) = 2.
    - We use only φ_τ(S) ≠ 1 and φ_v(S) ≤ R ≤ Z(P).

(Item 12's "≤ R" and "dim φ_τ(S) = 2" come from the H2.6 computation, which is the r = 1 analogue of O1 items 7 and 9. dim = 2 is used only in Remark 3.3.)

## 2. General lemmas

**Lemma 1 (CD data of H_v).** If [S : C_S(g)] = 4 for every g ∈ H_v ∖ D, the O1 Lemma 1 proof transfers verbatim, giving m(H_v) = m(D) and 𝒞(H_v) = 𝒞(D).
- At r = 1 the hypothesis holds when C_S(m_v) = U. We have U ≤ C_S(m_v) by item 7 and [S : U] = 4. Equality needs C_W(m_v) = R for this v, which d = 1 gives for at least one v.
- *Lemma 1 is not used in any closure below.*

**Lemma O5a (valid for EVERY witness; O1 Lemma 3 verbatim).** If H_1 ≅ H_2 ≅ H_3, then (M; f⁻¹(D), D) is a witness of order |P|/2. This contradicts minimality. **CLOSED.**

**Lemma 4 (Λ rules).** Put Λ₁(X) = [K_X, X] and Λ_{k+1}(X) = [Λ_k(X), X]. These are iso-invariant rules.

(a) Λ₁(N) = [I, N]·φ_τ(S) ≤ I. It is normal in P and nontrivial. Moreover Λ_k(N) ≤ I and Λ_k(N) ⊴ P for all k.
- K_N = IS is abelian, so [is, n] = [i, n][s, n]. Hence [K_N, N] = [I, N][S, N], and [S, N] = φ_τ(S) by item 12.
- [I, N] ≤ I since I ⊴ P, and φ_τ(S) ≤ R ≤ U ≤ I.
- φ_τ(S) ≠ 1.
- Normality: I, S and N are all normal in P, and commutators of normal subgroups are normal.

(b) Λ₁(G_v) = Λ₁(N)·φ_v(S).
- K_{G_v} = K_N is abelian and normal in P, and G_v = N⟨m_v⟩.
- Hence [K_N, G_v] = [K_N, N][K_N, m_v] (O1 Lemma 4(ii) argument).
- [K_N, m_v] = [IS, m_v] = [S, m_v] = φ_v(S), since m_v centralizes I.

(c) Λ_k(G_v) = Λ_k(N) for all k ≥ 2.
- φ_v(S) ≤ R ≤ Z(P), so Λ₂(G_v) = [Λ₁(N), G_v] = [Λ₁(N), N][Λ₁(N), m_v] = Λ₂(N), because Λ₁(N) ≤ I.
- Induct on k.

(d) Λ_k(M) = Λ_k(D) for all k.
- Λ₁(D) = [C, D] = [K_M S, D] = [K_M, D], since S ≤ Z(D).
- Λ₁(M) = [K_M, D·H_M] = [K_M, D], since H_M centralizes K_M (item 7).
- Inductively, Λ_k ≤ K_M is centralized by H_M, so [Λ_k, M] = [Λ_k, D].

(e) |Λ_k(M)| = |Λ_k(N)| for all k, via f. Combined with (d): |Λ_k(D)| = |Λ_k(N)|.

**Lemma 5 (absorption family 𝔉 — new).** Let w_2, w_3, … be arbitrary words, with verbal subgroups w_i(X). Put Θ_1 = Λ₁ and Θ_i(X) = [Θ_{i−1}(X), w_i(X)]. Every Θ_i is an iso-invariant rule. Then for all i ≥ 2:
- Θ_i(G_v) = Θ_i(N) ≤ I, and Θ_i(N) ⊴ P;
- Θ_i(M) = Θ_i(D) for all i ≥ 1.

The Λ_k are the special case w_i = x.

*Proof.*
- For X ∈ {N, G_v}, Θ_i(X) ≤ I for all i ≥ 1, by Lemma 4(a), (b) and because I ⊴ P.
- Level 2. Θ_2(G_v) = [Λ₁(N)φ_v(S), w_2(G_v)] = [Λ₁(N), w_2(G_v)], since φ_v(S) is central.
  - Let ρ : P → Aut(I) be the action. m_v centralizes I, so ρ(G_v) = ρ(N).
  - ρ is a homomorphism, so ρ(w(Y)) = w(ρ(Y)). Hence ρ(w_2(G_v)) = ρ(w_2(N)).
  - [J, Y] for J ≤ I depends only on ρ(Y). So Θ_2(G_v) = [Λ₁(N), w_2(N)] = Θ_2(N).
- Induction on i gives the higher levels.
- Normality: Θ_i(N) is a commutator of a P-normal subgroup with w_i(N), which is characteristic in N ⊴ P.
- M side. Let σ : M → Aut(K_M). Then σ(M) = σ(D), since M = D H_M and H_M acts trivially. So σ(w(M)) = σ(w(D)).
  - Level 1 is Lemma 4(d).
  - Inductively, Θ_{i−1}(M) = Θ_{i−1}(D) ≤ K_M, so [Θ_{i−1}, w_i(M)] = [Θ_{i−1}, w_i(D)]. ∎

**Lemma 6 (forward propagation — new).** Let Θ ∈ 𝔉 with Θ(D) = Θ(N) =: J, and let Θ′ = [Θ, w(·)] be its one-step extension. Then Θ′(D) = Θ′(N).

*Proof.*
- Θ′(D) = [J, w(D)] ≤ [J, w(N)] = Θ′(N), since w(D) ≤ w(N).
- |Θ′(D)| = |Θ′(M)| (Lemma 5) = |Θ′(N)| (f). So the inclusion is an equality. ∎

**F13 application (used by O5b and O5c).** Suppose an iso-invariant rule Θ has Θ(M) = Θ(N) = Θ(G_v) = J ≠ 1 for all v. Then J ≤ I ≤ C ≤ D, and J ⊴ P because J = Θ(N) and N ⊴ P. F13 makes P/J a smaller witness, a contradiction.

## 3. The exhaustive split

All cases below assume not O5a.

**O5a:** H_1 ≅ H_2 ≅ H_3. **CLOSED** (Lemma O5a).

**O5b:** for some Θ ∈ 𝔉 of depth ≥ 2 (for example some Λ_k with k ≥ 2), Θ(N) ≠ 1 and Θ(D) is comparable (⊆ or ⊇) with Θ(N).
- *Closure.* |Θ(D)| = |Θ(N)| by Lemma 5 and f. So comparability gives Θ(D) = Θ(N), hence Θ(M) = Θ(D) = Θ(N) = Θ(G_v) by Lemma 5, and this is ≠ 1. Apply F13. **CLOSED.**
- This generalizes O1b from Λ_k to the whole family 𝔉.

**O5c:** Λ₁(D) is comparable with Λ₁(N), and φ_v(S) ≤ Λ₁(N) for every v.
- *Closure.* Equal orders (Lemma 4(e)) and comparability give Λ₁(M) = Λ₁(D) = Λ₁(N).
- By Lemma 4(b), Λ₁(G_v) = Λ₁(N) for all v.
- Λ₁(N) ≠ 1 by Lemma 4(a). Apply F13. **CLOSED.**

**Remark 3.3.** If dim R = 2, then φ_τ(S) = R (item 12) contains every φ_v(S). So the second condition of O5c is automatic and O5c reduces to comparability.

**O5d (residual = not O5a, not O5b, not O5c).** Let c be the K-length: the least c with Λ_c(N) = 1. Then c ≥ 2 by Lemma 4(a).
- Λ_c(D) has the same order as Λ_c(N) = 1 (Lemma 4(e)), so Λ_c(D) = Λ_c(N).
- Let k₀ be the least k ≥ 1 with Λ_k(D) = Λ_k(N).
- If 2 ≤ k₀ < c, then O5b holds. So k₀ ∈ {1, c}.

**O5d-1 (k₀ = c; OPEN).**
- Λ_k(D) ≠ Λ_k(N) for 1 ≤ k < c. Since the orders are equal, the two are incomparable.
- Λ₁(D) and Λ₁(N) are incomparable as well (unequal, with equal orders). Hence for c = 2 the level-one condition is automatic, which needs no dim R hypothesis, unlike O1d.
- Every depth-≥2 Θ ∈ 𝔉 with Θ(N) ≠ 1 has Θ(D) incomparable with Θ(N).
- Terminal terms:
  - Z_N := Λ_{c−1}(N) ≠ 1. It lies in I, is centralized by N (Λ_c(N) = 1) and by every m_v. So it is central in P = N H_M, using H_M = A⟨m_v⟩ and A = C_N(C). Since C is elementary, Z_N ≤ R.
  - Z_M := Λ_{c−1}(D) = Λ_{c−1}(M) ≤ K_M is centralized by M (Λ_c(M) = Λ_c(D) = 1). So Z_M ≤ U.
  - Z_M ≠ Z_N, with |Z_M| = |Z_N|.

**O5d-2 (k₀ = 1, i.e. Λ₁(D) = Λ₁(N) =: J, but not O5c; OPEN).**
- By Lemma 6, Λ₂(D) = Λ₂(N). Not O5b forces Λ₂(N) = 1, i.e. c = 2.
- So J ≤ I is centralized by N and by all m_v, hence J ≤ Z(P) ∩ C ≤ R.
- φ_τ(S) ≤ J by Lemma 4(a).
- Not O5c means φ_v(S) ⊄ J for some v. Then φ_v(S) ⊄ φ_τ(S), so dim R ≥ 3 (Remark 3.3).
- Here Λ₁(M) = Λ₁(N) = J, but Λ₁(G_v) = J·φ_v(S) ⊋ J. The same rule Λ₁ fails on G_v, so F13 cannot be applied with Λ₁.
- *Note:* iso-invariance relates M and N only, not G_v. So |Λ₁(G_v)| > |J| is **not** a contradiction. (An earlier version of this draft wrongly used |Λ₁(M)| = |Λ₁(G_v)|.)

Exhaustiveness: O5a ∪ O5b ∪ O5c ∪ O5d-1 ∪ O5d-2 covers the leaf, because k₀ ∈ {1, c} in O5d and k₀ = 1 means level-one equality.

### 3.1 What is missing

O5d-1 needs an iso-invariant rule that singles out a nontrivial common normal subgroup when the Λ-towers of D and N are pairwise incomparable down to central terminal terms Z_M ≤ U and Z_N ≤ R.

O5d-2 needs a rule that, on G_v, discards the extra central plane φ_v(S) ≤ R while keeping J. Candidates tried, none decisive:
- Λ₁(X) ∩ Φ(X): fails, because φ_v(S) ≤ G_v′.
- Λ₁(X) ∩ Λ₁-of-a-characteristic-subgroup: N is not known to be characteristic in G_v.
- Ω₁Z(X) ∩ Λ_{c−1}(X): this is Z_N on N and Z_M on M, so nothing new.
- An even-word level-1 absorption [K_X, w(X)] with w ∈ Φ(F): this would need ρ_{K_N}(m_v) to commute with ρ_{K_N}(N), i.e. [t, m_v] ∈ C_P(K_N). Only [D, m_v] ≤ A = C(C) is known; [t, m_v] ∈ D is not known to lie in A. **Not established, so not used.**

## 4. GAP

File `L3/o5_absorb.g`, output `L3/o5_absorb.out`. It tests the abstract "central involutive extension" lemma behind the even-word idea in §3.1:
- Setup: G nonabelian of order 16/32/64, N maximal, K ⊴ G abelian with K ≤ N, and m ∈ G ∖ N with m² ∈ C_G(K) and [N, m] ≤ C_G(K).
- Claim: [K, w(G)] = [K, w(N)] for w ∈ {Φ, γ₂, γ₃, ℧₂}, and [J, G] = [J, N] for J = [K, N] whenever m centralizes J.

Results: see §4.1.

The test is **only** a sanity check of a group-theoretic lemma whose hypothesis is not available in O5, so it supports no closure. Lemma 5 as stated (depth ≥ 2, operator group acting on I) is elementary and needs no test: ρ_I(G_v) = ρ_I(N).

### 4.1 Run results

- Order 16: 702 tests, 0 failures.
- Order 32: 20712 tests (cumulative), 0 failures.
- Order 64: the run was cut off by `timeout 560` (exit 124) before the order-64 line printed.
- **nontrivial = 0 throughout.** Every tested [K, w(G)] was trivial at these orders, so the check is vacuous. It gives no evidence either way for the even-word idea, which in any case is unused.

## 5. Relation to O1d

Lemmas 5 and 6 transfer verbatim to O1, replacing K_N = IS, φ_τ(S) by K_N = IW, Λ₁(N) = [I, N]. So:
- O1b is generalized to the 𝔉 family.
- O1d splits the same way into O1d-1 (k₀ = c) and O1d-2 (k₀ = 1, c = 2, J ≤ R, some [W, m_v] ⊄ J, dim R ≥ 3).

In O1d-1 the level-one incomparability is automatic (equal orders, unequal sets), which answers the L2 review's caveat about level one. The review's point that "every [W, m_v] must escape" in the level-one-equality case is **not** reproduced. Only "some v escapes" follows (not O5c). The extension to all v would need G_v-to-G_v order comparisons, which are not iso-invariants.

Suggested Lean leaf schema: one shared residual leaf, "Λ-towers incomparable or level-one equality with escaping φ_v", for O1d and O5d.

# leaf_O6 — uniform-proof attempt (L2, informal)

Status: **NOT PROVED.** The leaf is refined into an exhaustive split:
- 2 sub-branches CLOSED;
- 1 sub-branch reduced to a single explicit condition (a descent criterion);
- 3 sub-branches still OPEN.

Citations: only accepted sources are used (c4 H2.3/H2.7/H2.8/H2.9, c3 H5.5/H5.7, CASETREE F13/F15), plus the lemmas proved here.

## 0. Faithfulness of the Lean statement

The Lean leaf is
`leaf_O6 (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2) (indep : w.Independent) : False`.

`Branch 1 1` unpacks to:
- a minimum witness;
- MN = ⊤;
- W ≤ D;
- ¬ H_M ≤ D;
- r = d = 1.

`b = 2` is the lineMax of relIndex H_N in cd-H(G_v). This is uniform over the three lines: H_{G_v} ∩ N = H_N (H5.7), and the G_v are isomorphic.

`Independent` says the three K(G_v) are pairwise distinct. This is equivalent to linear independence of λ1, λ2, λ3 in B* (B = K_N):
- each λ_i is nonzero, since λ_i(w) = 1;
- a pairwise coincidence is excluded by the hypothesis;
- λ1 + λ2 + λ3 = 0 is impossible, since its value at w is 1.

The leaf matches CASETREE row O6. It has no s-split, so all values of s = dim(N/D) are in scope. No mismatch was found (cf. review_L1 issues 1 and 3: neither affects O6).

## 1. Notation

- H = H_N and B = K_N.
- For each line v_i, h_i ∈ H_{G_i} ∖ N.
- h_i acts on B as τ_i = 1 + z_i λ_i, where z_i = [w, h_i]. Z = ⟨z1, z2⟩ ≤ R, with z3 = z1 + z2 (b = 2).
- y = h1 h2 h3 ∈ N. It acts on B as 1 + z1(λ1 + λ3) + z2(λ2 + λ3).
- m(X) is the optimal weight and C(X) is the set of optimal pairs (A, C_X(A)).

## 2. Proved lemmas (all of O6)

**O6.1.** y ∈ N ∖ H_N. Hence H_N < N, H_M < M, and [K_N, N] ⊇ Z ≠ 1.

*Proof.*
- λ1 + λ3 and λ2 + λ3 are linearly independent (by Independent), so [B, y] = (y − 1)B = Z ≠ 1.
- So y does not centralise K_N. Since C_N(K_N) = H_N (mutual centralisers), y ∉ H_N.
- H_M = M would force H_N = H_M ∩ N = N; the same argument handles that case. ∎

**O6.2.** m(P) = m(M) = m(N) = m(G_i) (H2.7, alternative 1; alternative 2 contradicts O6.1).

**Interval lemma.** For normal X ⊴ Y with m(X) = m(Y):
- C(X) = C(Y) ∩ [K_X, H_X];
- C_Y(K_X) = H_X and C_Y(H_X) = K_X;
- H_X ≤ H_Y and K_Y ≤ K_X.

*Proof.*
- For A ∈ C(X), the pair (A, C_Y(A)) has weight |A|·|C_Y(A)| ≥ m(X) = m(Y). So C_Y(A) = C_X(A) and A ∈ C(Y).
- Conversely, take A ∈ C(Y) between K_X and H_X. Then A ≤ X and C_X(A) = C_Y(A), so A ∈ C(X).
- The greatest and least elements follow.
- GAP sanity check (`leaf_O6_cdcheck.g`): every normal pair X ⊴ Y with m(X) = m(Y) in groups of order 16 and 32 passes, 207 tests with 0 failures. The order-64 run did not finish in 9 minutes.

Consequences:
- C_P(K_N) = H_N, so P/H_N acts faithfully on K_N.
- The same holds for M, G_i, and D (when s ≥ 2).

**Tightness.** For A ⊇ H_X: |A/H_X| ≤ [K_X : C_{K_X}(A)], with equality iff A ∈ C(P).
- If A ≤ X and A ⊋ H_X, the inequality is strict (greatestness of H_X).
- Hence every A ∈ [H_M, H_P] other than H_M lies outside M. The same holds for N.

**O6.3 (target subgroup).** [K_N, P] = [K_N, N] = [K_{G_i}, G_i] =: J_N.
- Z = (y − 1)B ⊆ [B, N], and [B, h_i] = ⟨z_i⟩ ⊆ Z. This gives the first equality.
- The last equality is H2.7.

So F13 descent (rule X ↦ [K_X, X]) applies **iff [K_M, M] = J_N**. Since |[K_M, M]| = |J_N| (H2.7), one inclusion suffices.

**O6.4 (Boolean cube).**
- H_{G_i} ∩ H_{G_j} = H_N.
- H* := H_{G1} H_{G2} H_{G3} has H*/H ≅ C2³ and H* ∈ C(P).
- C_P(H*) = K_0 := ∩ ker λ_i, which has index 8 in B.
- H* ∩ N = H⟨y⟩.

Hence:
- ℓ[H_N, H_P] ≥ 3;
- ℓ[H_M, H_P] = ℓ[H_N, H_P] (length identity, with ℓC(M) = ℓC(N));
- H_P N = P.

*Proof.* τ1, τ2, τ3 commute modulo the action on B, and each fixes exactly ker λ_i. Tightness with linear independence of the λ_i gives |H*/H| = 8 = [B : K_0]. ∎

**O6.5 (s ≥ 2 forces imageN = 2).** Let q = |H_M D / D|.
- **H_N D = N is impossible.** H2.9 then gives H_N = N, contradicting O6.1.
- **H_N ≤ D is impossible.** The interval lemma for D ⊴ N gives H_N ≤ H_D. But for s ≥ 2 the branch hypotheses give q ≥ 2 together with H_M ∩ N = H_N, and H_N ≤ H_D contradicts this.
- **Conclusion.** q ≠ 1 because H_M ≰ D. So q ∈ {2, 4} and |H_N D / D| = 2.
- **Further facts.** H_M ∩ H_N = H_D, K_D = K_M K_N, and [K_D : K_M ∩ K_N] = q². All K's are elementary abelian (H5.5).

## 3. The refined split (exhaustive)

```
O6  (Branch 1 1, b = 2, Independent)
├─ s = 1                                   O6c   OPEN
└─ s ≥ 2
   ├─ H_N D = N                            CLOSED (O6.5)
   ├─ H_N ≤ D                              CLOSED (O6.5)
   └─ |H_N D/D| = 2
      ├─ q = 2                             O6a
      │  ├─ (a) exactly one odd lift       reduced: closed unless z0 ∉ [I,D] + ⟨z1⟩   (O6a-a*)
      │  ├─ (a') both lifts odd            CLOSED (y ∈ D H_N ⇒ descent, H2.8)
      │  └─ (b) both lifts even            OPEN
      └─ q = 4                             O6b   OPEN
```

## 4. O6a (s ≥ 2, q = 2): partial results

Setting (H2.8):
- H_M = H_D⟨h0⟩ and H_N = H_D⟨e⟩ with e ∈ t²D, so H_N ≤ K.
- I := K_M ∩ K_N = K_{G0} = ker λ0, and H_{G0} = H_M H_N.
- E := K_D = I ⊕ ⟨w⟩ ⊕ ⟨k⟩, with K_N = I⟨w⟩ and K_M = I⟨k⟩.

Here a lift is h_i (i = 1, 2) chosen in H_{G_i}, and it is *even* if it lies in M.

- **Both lifts odd ⇒ descent.** h1h2 ∈ M, and y ∈ D H_N. The two inclusions then follow exactly as in H2.8. CLOSED.
- **Even lift facts.** For an even lift h1 ∈ M ∩ H_{G1}:
  - C_E(h1) = ker λ1 exactly (tightness in M);
  - (h1 − 1)E = ⟨z1, c1⟩ with c1 = (h1 − 1)k;
  - U ≤ I ∩ ker λ1.
- **General descent criterion.**
  - [K_N, N] = [I, N] + Z = [I, N], since Z ⊆ [I, N] by O6.3 applied with I = K_{G0}.
  - [K_M, M] ⊇ [I, M], and [I, M] is P-normal.
  - So descent holds as soon as some odd g ∈ N ∖ D has [I, g] ⊆ [I, M].
- **Sub-case (a): exactly one odd lift (h2).**
  - Then y ∉ D generates N/D. So N = D⟨y⟩, [K_N, N] = [I, D] + Z, and [I, M] ⊇ [I, D] + ⟨z1⟩.
  - Descent holds iff z2 (equivalently z0 := z1 + z2) ∈ [I, D] + ⟨z1⟩.
  - Remaining open condition **O6a-a\***: z0 ∉ [I, D] + ⟨z1⟩.
- **Sub-case (b): both lifts even (H* ≤ K, y ∈ D).** OPEN. The criterion above needs an odd g with [I, g] ⊆ [I, M]. The natural candidate is the odd generator of H_N D, but no control over [I, e] was obtained.

## 5. O6b (s ≥ 2, q = 4): partial results

- H_M/H_D ≅ V (the Klein four group), and H_N/H_D is a plane with L = H_N ∩ D.
- Take lifts m_v ∈ H_M ∩ G_v. Then exactly one holds:
  - m_v ∈ H_{G_v} and λ_v|_I = 0, or
  - C_{K_N}(m_v) = I exactly.
- At most two v are of the first kind, by linear independence in the 2-dimensional (K_N/I)*.
- Each ℓ ∈ L ∖ H_D fixes exactly K_N.
- No descent or contradiction was obtained. OPEN.

## 6. O6c (s = 1)

Essentially untouched. One observation: ℧1(K_N) = ℧1(K_{G_i}) always holds. So F13 descent with the rule X ↦ ℧1(K_X) closes the case **℧1(K_M) = ℧1(K_N) ≠ 1**. The remaining cases are OPEN.

## 7. Files

- `leaf_O6_cdcheck.g`: GAP check of the interval lemma.
- `leaf_O6_cdcheck.out`: its output (orders 16 and 32: 207 tests, 0 fails; order 64 timed out).

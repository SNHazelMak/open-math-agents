# leaf_O2 — L4 draft (cycle 3, uniform-proof direction)

**Status: OPEN.** No uniform proof was found. This round adds:

- a general, GAP-screened lemma (CD-I) that applies to every branch with m(X)=m(P);
- an exact counting identity on H/F;
- a coset-involution identity;
- structural facts for the n=1 rows.

None of these closes a residual row. The residual list is unchanged from L3: R1.1, R1.2a, R1.2b, R1.3, R2.2, R2.3, R3.1, R3.2a, R3.2b, R3.3. The new constraints are attached to those rows in §6.

Lean statement (Skeleton.lean ~4344):
`leaf_O2 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N) (proper : w.HP ⊔ w.M ≠ ⊤) : False`.

## 0. Setup and inputs

The notation is the one in L2 §1–2 and L3, with the L3-review corrections applied:

- the Lemma S fibre formula is f⁻¹(s) = (f|_S)⁻¹(s)⟨ξ⟩;
- the nilpotency-length inference in Lemma T is deleted;
- the §4.3 descent needs e'=3.

Objects:

- H = H_P, C = K_P = Z(H).
- F = H_N, B = H_M, B_i = H_{G_i}, K_i = Z(B_i).
- A = H_D, T = K_D.
- Q = P/H ≅ N/F ≅ G_i/B_i, and Q_0 = K/H.
- f : Q → Q_0 has kernel ⟨ξ⟩, and n = log₂|Q|.

Facts used:

- HN = P and H∩N = F.
- B_i = H∩G_i, with [H:F]=4 and [H:B_i]=2. So H/F ≅ C_2², and its three lines are the B_i/F.
- HM = K and [H∩M:B]=2.
- m(X)=m(P) for X ∈ {N, M, K, N∩K, D, G_i}. This is the defining property of the (2,1) branch together with the O2 hypotheses; see L2 §1.

## 1. Lemma CD-I (general; new)

**Lemma CD-I.** Let X ⊴ P (normality is not needed for (i)–(iii)) with m(X)=m(P). Then:

1. 𝒞(X) = {A ∈ 𝒞(P) : A ≤ X and C_P(A) ≤ X}.
2. 𝒞(X) = 𝒞(P) ∩ [K_X, H_X]. In particular H_X, K_X ∈ 𝒞(P) and K_X = C_P(H_X).
3. If H_P ≤ X, then H_X = H_P, K_X = K_P and 𝒞(X) = 𝒞(P).
4. For an arbitrary subgroup X ≤ P: m(X)=m(P) ⇔ ∃ A ∈ 𝒞(P) with A·C_P(A) ≤ X.

*Proof.*

(i) Let A ∈ 𝒞(X). Then

m(P) = m(X) = |A||C_X(A)| ≤ |A||C_P(A)| ≤ m(P).

So equality holds throughout: C_X(A) = C_P(A) (hence C_P(A) ≤ X) and A ∈ 𝒞(P).

Conversely, let A ∈ 𝒞(P) with A, C_P(A) ≤ X. Then C_X(A) = C_P(A), so |A||C_X(A)| = m(P) = m(X), and A ∈ 𝒞(X).

(ii) Members of 𝒞(X) lie in [K_X, H_X], and (i) puts them in 𝒞(P).

For the converse, take A ∈ 𝒞(P) with K_X ≤ A ≤ H_X. Then A ≤ X. Centralizers reverse order, so C_P(A) ≤ C_P(K_X). By (i), C_P(K_X) = C_X(K_X) = H_X ≤ X. Apply (i).

(iii) H_P ∈ 𝒞(P), H_P ≤ X and C_P(H_P) = K_P ≤ H_P ≤ X. By (i), H_P ∈ 𝒞(X), so H_P ≤ H_X. Also H_X ∈ 𝒞(P), so H_X ≤ H_P. Then use (ii).

(iv) (⇐) For any A' ≤ X we have |A'||C_X(A')| ≤ |A'||C_P(A')| ≤ m(P), so m(X) ≤ m(P). The given A attains m(P) inside X, so equality holds. (⇒) Take A = H_X and use (i). ∎

**GAP screen** (`leaf_O2_cdi.g` / `.out`). The script loops over all groups of order 8, 16, 32 and 64 and every normal X with m(X)=m(P), checking (i)–(iv) literally.

| order | normal X tested | with m(X)=m(P) | counterexamples |
|---|---|---|---|
| 8 | 40 | 11 | 0 |
| 16 | 272 | 46 | 0 |
| 32 | 2054 | 262 | 0 |
| 64 | run still in progress when this draft was written; results append to `.out` | | |

### 1.1 Consequences on O2

**(a) H_K = H, K_K = C, 𝒞(K) = 𝒞(P).** This is (iii), since H ≤ K. The same holds for any X ⊇ H with m(X)=m(P).

**(b) Exact counting identity on H/F.** Let π : H → H/F ≅ C_2².

Every A ∈ 𝒞(P) satisfies A, C_P(A) ≤ H. So A·C(A) ≤ G_i ⇔ A·C(A) ≤ B_i ⇔ π(A·C(A)) ≤ B_i/F.

By (i), applied to G_i and to N:

- |𝒞(G_i)| = e_0 + e_i,
- |𝒞(N)| = e_0,

where

- e_0 = #{A ∈ 𝒞(P) : π(AC(A)) = 0},
- e_i = #{A : π(AC(A)) = B_i/F}.

The G_i are pairwise isomorphic, so e_1 = e_2 = e_3 =: e, and

|𝒞(P)| = e_0 + 3e + e_full.

Conjugation by P acts trivially on H/F: each B_i = H∩G_i is normal in P, so P fixes all three lines of H/F ≅ C_2², and an automorphism of C_2² fixing all three lines is the identity. So π(AC(A)) is constant on P-classes, and the identity refines to P-orbits.

It also refines to intervals. Applying (ii) gives [K_i, B_i] ∩ 𝒞(P) of size e_0+e for each i, and [K_N, F] ∩ 𝒞(P) of size e_0.

**This gives no contradiction by itself.** It is a necessary condition that any candidate witness must satisfy, and it could serve as a Lean-checkable pruning lemma for the R-rows with small 𝒞(P).

**(c) Uniform reformulation of the interval facts.** Each of the following is now a one-line corollary of (ii):

- K_N = CW is the least member of 𝒞(P) above C that lies in N together with its centralizer.
- K_M ≥ C with [K_M:C] = 4.
- T = K_D, A = H_D.

So L2 Lemmas 2.x that were proved ad hoc can be replaced by CD-I in Lean, which reduces Lean debt but not the math.

### 1.2 Transfer

CD-I is branch-independent. It applies verbatim to O4, O5d, O6 and O7, wherever m(X)=m(P) is known for an intermediate X. Part (iii) is the clean statement "CD lattice is unchanged on overgroups of H_P with the same measure".

## 2. Images in Q

Notation: q = [B:A].

1. FD = N∩K and [N : FD] = 2. So D maps onto Q_0 under N → N/F ≅ Q → Q_0. The same holds for M (via α).
2. q = 2: D∩F = A, and BD/D is a line.
3. q = 4: [D∩F : A] = 2, BD = M and |D/A| = |Q|.

These follow from the index bookkeeping of L2 §2 (|D| = |M|/2 and A = H_D, with D∩F ⊇ A of index ≤ 2).

## 3. Coset-involution identity

For X ∈ {P, N, G_i} and x ∈ Q, let ι_X(x) be the number of involutions in the H_X-coset of X that corresponds to x under the canonical iso X/H_X ≅ Q. Then:

1. **Identity.** P = N ∪ (G_1∖N) ∪ (G_2∖N) ∪ (G_3∖N), and the G_i∖N are disjoint. Their H-cosets match coset by coset, since G_i/B_i → P/H is the canonical iso. Hence

   ι_P = Σ_i ι_{G_i} − 2ι_N   (pointwise on Q).

2. **Support.** All involutions of P lie in K (L2 §2: Ω_1 ≤ K). So supp ι_X ⊆ Q_0 for all X.

3. **Twisting.** An iso G_i → G_j induces an automorphism β_{ij} ∈ Aut(Q), and then ι_{G_j} = ι_{G_i} ∘ β_{ij}⁻¹. Likewise α relates ι_M and ι_N on Q_0.

4. **n = 1.** No involution lies outside H: ι vanishes off the identity coset.

This is a genuine new invariant, but by itself it is consistent. Plugging in symmetric data (ι_{G_i} equal up to Aut(Q)) gives no contradiction. It is the natural input for a future involution count in rows R1.x, where Q = C_2 or C_4.

## 4. n = 1 structure (rows R1.x); unreviewed observations

Assume n = 1, so H = K, M ≤ H, and |P/H| = 2.

1. **Z(M) = C.**
   - C = Z(H) centralises M ≤ H, and C ≤ K_M ≤ M, so C ≤ Z(M).
   - M ∉ 𝒞(M) because H_M = B ≠ M. Hence |M||Z(M)| < |B||K_M| = (|M|/2)·4|C|, i.e. |Z(M)| < 2|C|.
   - So Z(M) = C.
2. **Every element of P∖K = P∖H has order ≥ 4.** This is §3.4.
3. **q = 2 (R1.1).**
   - D = A ≤ B. One line of H/F, say B_1/F, is distinguished by B ≤ B_1 (B = H_1 := H_M ∩ G_1 in L2 notation), and B_i = F·(B_i∩M).
   - So the S_3-symmetry among the G_i is broken to S_2 inside M.
   - Combined with §1.1(b), e_1 = e_2 = e_3 must hold even though M sees line 1 differently. This is the most promising asymmetry for a future R1.1 closure. Not yet converted to a contradiction.

## 5. Generalised Lemma T' (subsumes L3 Lemmas T and S)

Let χ be an isomorphism-invariant characteristic rule on 2-groups (e.g. Ω_1, ℧_1, Z, Φ, the derived subgroup), and set S = χ(Q) ≤ Q.

If [C,S] ≠ 0, then [C, f(S)] ⊉ [C,S]. Otherwise σ(X) := [K_X, preimage of χ(X/H_X)] gives a descent contradicting minimality, exactly as in L3 Lemma T. Intertwining along α also gives |[C, f(S)]| ≤ |[C,S]|.

For χ = Ω_1 and χ = Z this recovers L3 Lemmas T and S. It yields no new closures in the residual rows, because those rows were defined as the survivors of T and S.

## 6. Why O2 resists; refined residual list

**Obstruction.** In every residual row the C-module data is identical for all three G_i (K_i = C(W∩K_i), and each K_i is C plus a trivial line). So every invariant computed from (C, Q, f, ξ) and the action is S_3-symmetric, and cannot contradict the iso G_1 ≅ G_2 ≅ G_3.

A proof must therefore use the non-abelian structure of H (beyond Z(H)), or the extension classes of G_i over B_i. CD-I and the involution identity are the first tools of that kind in this leaf.

**Residual rows, unchanged as a set, with the new attached constraints.** These are Lean-encodable as extra hypotheses.

| row | new constraints from L4 |
|---|---|
| R1.1 | H=K; Z(M)=C; D=A ≤ B ≤ B_1 (line asymmetry); e_1=e_2=e_3; no involutions off H |
| R1.2a, R1.2b, R1.3 | H=K; Z(M)=C; e_1=e_2=e_3; no involutions off H; §2 index data |
| R2.2, R2.3 | 𝒞(K)=𝒞(P); D, M ↠ Q_0; ι-identity (§3) with supp ⊆ Q_0 |
| R3.1, R3.2a, R3.2b, R3.3 | same as R2.x; for q=4, BD=M and \|D/A\|=\|Q\| |

**Suggested L5 attack.** In R1.1, compute |𝒞(G_1)| and |𝒞(G_2)| through the M-side. G_1 ⊇ B ⊇ D while G_2 does not contain B. Then use CD-I(i) to count members of 𝒞(P) with A·C(A) ≤ B_1 versus ≤ B_2. A nonzero difference contradicts e_1 = e_2.

## 7. Summary

- **Proved (new, general):** Lemma CD-I (i)–(iv), and the counting identity e_1=e_2=e_3 with |𝒞(G_i)| = e_0+e and |𝒞(N)| = e_0.
- **Also new:** the coset-involution identity ι_P = Σι_{G_i} − 2ι_N; the n=1 facts Z(M)=C and "no involutions off H".
- **Not proved:** leaf_O2 itself. The 10 residual rows remain open.
- **Failed:** a uniform route via counting or CD comparison alone, for the symmetry reason in §6.

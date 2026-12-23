# leaf_O6_plane_s1_eq: L4b math draft (uniform-proof direction)

**Status: partial. The leaf is NOT closed.** I prove two order-free lemmas valid in the whole leaf
(and in the strict sibling). I close two sub-branches (cyclic top over an abelian A, at q = 4, for
both projections of H). The rest is split into five precise residuals. No order hypothesis is
used, except in the remark that quotes the L4b computer exclusion of order 8192.

Sources: `L3/leaf_O6_draft.md` §§1, 8; `L3/leaf_O6_review.md` §4; `L4b/leaf_O6_plane_s1_eq_yes.md`
("NO-side reductions"). GAP screen: `L4b/o6eq_check/lemma1.g`, output in `lemma1.out`.

## 0. Hypotheses and notation (Skeleton `O6.planeEqual ∧ ¬ O6.sharedDirection`)

D = M∩N, M/D = V ≅ C2², N/D ≅ C4, P/D = M/D × N/D. Plane: H_M D = M. s = 1. Equal weight
m(D) = m(P), so m(X) = m(P) for X ∈ {D, M, N, G_i, P}. Then the optimal pairs of D are optimal in
every such X.

Write A = H_D, E = K_D = Z(A), H = H_N, B = K_N = Z(H), C = K_M = Z(H_M), I = B∩C. From L3 §8:
A = H_M∩H, E = CB, and q = [H_M:A] = [H:A] = [E:C] = [E:B] = [B:I] = [C:I] ≥ 4. The image of H
in N/D has order 2 or 4 (`imageN`). All of these subgroups are normal in P.

Because the pairs (A,E), (H_M,C) and (H,B) are optimal in P, we have:

* C_P(E) = A, C_P(C) = H_M, C_P(B) = H.
* C_H(C) = A and C_{H_M}(B) = A. So H/A acts faithfully on C and H_M/A acts faithfully on B.

W = Ω1Z(N) ≤ Z(N) ≤ C_N(H) = B ≤ E ≤ A ≤ H_M. Elements of H_M in direction i act on W like every
element of G_i∖N. N centralizes W and [G_i:N] = 2, so [w,H_M] = Z, the central plane
{1, z_1, z_2, z_3} ≤ R (L3 §1).

Put **L_M = H_M∩D** and **L_N = H∩D**. Both are normal in P. Also
[L_M:A] = q/4, [H:L_N] = imageN and [L_N:A] = q/imageN.

## 1. Lemma 1 (commuting factors; order-free, whole leaf)

**(a)** [N, H_M] ≤ L_M and [M, H] ≤ L_N.

*Proof.* H_M and N are normal in P, so [N,H_M] ≤ H_M∩N. Also H_M ≤ M, so H_M∩N ≤ M∩N = D. Hence
[N,H_M] ≤ H_M∩D = L_M. The second inclusion has the same proof. ∎

**(b)** M/L_M = D/L_M × H_M/L_M ≅ D/L_M × C2². Moreover H_M/L_M is central in M/L_M.

*Proof.*
* By (a), [D,H_M] ≤ L_M, so the two factors commute.
* Both factors are normal in M. Their intersection is (D∩H_M)/L_M = 1.
* Their product is M, because H_M D = M.
* H_M/L_M ≅ H_M D/D = M/D ≅ C2².
* H_M/L_M is central because [H_M, M] = [H_M, H_M D] ≤ H_M′[H_M, D] ≤ L_M. Here H_M/L_M is
  abelian, so H_M′ ≤ L_M. ∎

**(c)** Suppose imageN = 4, i.e. HD = N. Then:

* N/L_N = D/L_N × H/L_N ≅ D/L_N × C4, and H/L_N is central.
* D/L_M ≅ M/H_M and D/L_N ≅ N/H. These two are isomorphic via any iso f: M → N, since f(H_M) = H.
* With Y = L_M L_N we get M/Y ≅ D/Y × C2² and N/Y ≅ D/Y × C4.

By Remak–Krull–Schmidt (cancellation of the common factor), **M/L_M ≇ N/L_N and M/Y ≇ N/Y**.
Hence no isomorphism f: M → N satisfies f(L_M) = L_N or f(Y) = Y. In particular, image 4 closes
whenever L_M and L_N (or Y in both kernels) are cut out by one isomorphism-invariant rule.

*Proof.* The proof is the same as (b), using N = HD and [D,H] ≤ L_N. For Y: Dedekind gives
D∩H_M Y = L_M Y = Y and H_M∩Y = L_M. ∎

**(d) Consequences with the accepted faithful-action facts.**

P = H_M N, because M = H_M D ≤ H_M N. By (a), P/N therefore acts trivially on N/L_M. So:

* r8 Theorem 6 (faithful action on N^ab) forces L_M ⊄ N′.
* c2 H2.5 (minimum witness: P/N acts faithfully on DΦ(N)/Φ(N)) gives the stronger statement
  L_M ⊄ Φ(N). Indeed [D,P] ≤ [D,H_M]^N·[D,N] ≤ L_M N′.

Symmetrically, in image 4 we have P = HM, and P/M acts trivially on M/L_N.

**GAP screen** (`o6eq_check/lemma1.out`, all five L4b plane candidates of order 8192, which are
equal-weight planes with q = 4):

* Both inclusions in (a) hold.
* In each candidate, M/L_M ≅ SG(8,5) = C2³ and D/L_M ≅ C2.
* In cand_2 (image 4), N/L_N ≅ SG(8,2) = C4×C2 and M/Y ≅ C2³, as (c) predicts.
* L_M ⊄ Φ(N) and L_M ⊄ N′ in every candidate.

## 2. Lemma 2 (q = 4)

If q = 4, then:

* L_M = A and H_M/A ≅ C2² is central in M/A.
* If also imageN = 4, then L_N = A, H/A ≅ C4, and P/A ≅ D/A × C2² × C4. The last claim holds
  because [D, H_M H] ≤ A and H_M H∩D = L_M L_N = A by the projection to P/D.
* If imageN = 2, then [L_N:A] = 2 and H/A has order 4. It is cyclic or elementary.

*Proof.* Compare orders, using [H_M:L_M] = 4 and [H:L_N] = imageN, then apply Lemma 1. For
H_M H∩D: if mh ∈ D with m ∈ H_M and h ∈ H, then the images of m and h lie in the complementary
factors V and C4 of P/D, so both lie in D. ∎

## 3. Proposition 3 (cyclic top over abelian A; CLOSES two sub-branches)

**If q = 4, A is abelian and H/A is cyclic, there is no witness.** This is the L4b "cyclic top
obstruction", re-derived here with every step written out. It does not depend on imageN.

*Proof.*
1. A = Z(A) = E. Write H = E⟨h⟩ with hA of order 4.
2. E is abelian and normal, so e ↦ [e,h] is a homomorphism E → E whose image [E,h] is
   h-invariant. Also [e,h²] = [e,h][e,h]^h ∈ [E,h]. Hence H′ = [E,h].
3. |H′| = [E : C_E(h)] = [E : C_E(H)] = [E : E∩C_P(H)] = [E:B] = 4.
4. Every iso f: M → N maps H_M onto H, so |H_M′| = 4. But H_M′ ≥ [w,H_M] = Z (§0), and |Z| = 4.
   So H_M′ = Z, which is central in P and elementary.
5. Therefore H′ = f(H_M′) is central in H and of exponent 2.
6. For e ∈ E: [e,h²] = [e,h][e,h]^h = [e,h]² = 1. So h² ∈ C_H(E) = H∩C_P(E) = H∩A = A.
7. This contradicts hA having order 4. ∎

**Closed sub-branches:**
* **E4a:** imageN = 4, q = 4, A abelian. Lemma 2 gives H/A ≅ C4, so Proposition 3 applies.
* **E2a:** imageN = 2, q = 4, A abelian, H/A ≅ C4.

GAP consistency: cand_2 (image 4, q = 4, A abelian) has |H_N′| = 4 but |H_M′| = 8. This matches
step 4 and is exactly why its tops are not isomorphic.

## 4. Remark: the L4b order-8192 exclusion

`L4b/leaf_O6_plane_s1_eq_yes.md` excludes every minimum witness of order 8192 in this leaf. It uses
the counting argument that forces A = E, q = 4, |E| = 256, the cyclic-top case, and a finite
binary nullspace enumeration (`verify.py`).

This draft did not re-audit that argument. It should be cited only as computer-assisted and
unreviewed. Combined with r11 Theorem 18, it would put a minimum witness in this leaf at order
≥ 16384.

## 5. Refined exhaustive split of leaf_O6_plane_s1_eq

The split runs over imageN ∈ {2,4}, then q = 4 versus q ≥ 8 (q is a power of 2), then A abelian
or not, then the type of H/A when |H/A| = 4.

| Sub-branch | Conditions | Status |
|---|---|---|
| E4a | imageN = 4, q = 4, A abelian | **CLOSED** (Prop. 3 + Lemma 2) |
| E4b | imageN = 4, q = 4, A nonabelian | OPEN |
| E4c | imageN = 4, q ≥ 8 | OPEN |
| E2a | imageN = 2, q = 4, A abelian, H/A cyclic | **CLOSED** (Prop. 3) |
| E2b | imageN = 2, q = 4, H/A ≅ C2² (A arbitrary) | OPEN (order 8192 excluded only by the unaudited L4b computation) |
| E2c | imageN = 2, q = 4, A nonabelian, H/A cyclic | OPEN |
| E2d | imageN = 2, q ≥ 8 | OPEN |

Exhaustiveness: q ≥ 4 is a power of 2, and |H/A| = q = 4 forces H/A ∈ {C4, C2²}. In image 4 with
q = 4, H/A ≅ C4 by Lemma 2.

**Additional constraints on the open residuals:**
* E4b and E4c: Lemma 1(c) applies. M/L_M ≅ Q × C2² and N/L_N ≅ Q × C4 with Q ≅ M/H_M ≅ N/H. Every
  iso f: M → N moves L_M off L_N, and in E4b f(A) ≠ A.
* E4b (L(·) denotes the CD lattice): f(A) ∈ L(N) is normal with H/f(A) ≅ C2² and h² ∈ f(A).
  Modularity gives A f(A) ∈ {A⟨h²⟩, H}. To close E4b, describe A intrinsically in (M, H_M), for
  example as the unique normal member X of L(M) below H_M with H_M/X ≅ C2² central and M/X split
  over H_M/X.
* In every open residual: L_M ⊄ Φ(N) (minimum witness, c2 H2.5).

**Observation for E2b/E2c/E2d (GAP only, not proved):** in all four image-2 candidates, D ≤ H
(L_N = D), i.e. H = D⟨t²⟩. L4b proves this only at order 8192 (its step 1). If it held in general,
then H would be the preimage of the order-2 subgroup of N/D. Lemma 1(b) would then give
M/L_M ≅ D/L_M × C2² against N/D ≅ C4, which is a candidate route to a Krull–Schmidt-type
contradiction.

## 6. Transfer to sibling leaves

* Lemma 1(a) and (b) use only that H_M ⊲ P and H_M D = M (plane), and H ⊲ P with H ≤ N. So they
  hold verbatim in `leaf_O6_plane_s1_strict`.
* Lemma 1(c) needs HD = N. It therefore applies to the strict leaf when imageN = 4.
* Proposition 3 needs equal weight (C_P(E) = A, C_P(H) = B, B ≤ E). It does not transfer to the
  strict leaf.

## 7. Lean encodability

* Lemma 1(a) and (b) are elementary subgroup facts (normality, Dedekind, product of commuting
  normal subgroups), and should be easy in Mathlib.
* Lemma 1(c) needs Krull–Schmidt cancellation, which Mathlib lacks. An alternative is a direct
  invariant: M/L_M has exponent max(exp Q, 2), and
  #{x : x² = 1} in Q × C2² is 4·#Ω₁(Q) versus 2·#Ω₁(Q) in Q × C4. This counting proof avoids
  Krull–Schmidt.
* Proposition 3 needs H′ = [E,h] for E abelian normal of index 4 with cyclic quotient. It is
  short.

Suggested Lean split of the leaf:
`(imageN = 4 ∧ q = 4 ∧ IsAbelian A) ∨ (imageN = 2 ∧ q = 4 ∧ IsAbelian A ∧ IsCyclic (H/A)) ∨ residuals`.
The first two disjuncts are closed by `prop3`.

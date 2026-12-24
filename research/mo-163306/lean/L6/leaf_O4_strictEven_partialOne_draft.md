# L6 draft — leaf_O4_strictEven_partialOne (uniform-proof direction)

Status: **leaf NOT closed.** New closed sub-cells: the *cyclic-Q* part of all
three a = 1 rows (`aOne_alpha_eps0`, `aOne_alpha_eps1`, `aOne_beta`), by a
uniform argument (Lemma X + Lemma Y + Corollary Z) that replaces the
review-rejected L5 §4 "cyclic verbal cut". It is the a = 1 analogue of the
accepted `aLarge_Q_cyclic` closure, done on Ω1(I) by a nilpotency-index count.
Residual cells after this round: `aOne_*_Qnoncyclic` (three rows) and
`aLarge_Q_noncyclic` (no change).

GAP screen: `L6/leaf_O4_strictEven_partialOne_layer.g` (checks the F2-linear
facts used in Corollary Z on 3200 random unipotent matrices, dims 2..9:
0 failures).

---

## 0. Setup (a = 1; everything below is from L4b/L5 accepted facts)

Notation as in L4b §1–§3 and L5 §1 (accepted parts only):

* B = K_M = H_M and C = K_N = H_N are abelian, normal and self-centralising in P;
  I = B ∩ C = Z(BC); T = B ∩ D = I; C0 = C ∩ D = I·W.
* B/I ≅ C/I ≅ C2²; [B,P] ≤ I; P acts trivially on B/I.
* w ∈ W \ R is an involution, C_P(w) = N, **C_B(w) = I** (this uses a = 1).
* f : M → N is the kernel isomorphism, f(B) = C.
* Q = P/BC ≅ N/C, |Q| = e ≥ 8 (strictEven gives 8 ≤ e; at a = 1, |Q| = e).
  Q acts on I (B and C act trivially on I since both are abelian and contain I).
* φ : Q = N/C → Q, φ(xC) = f⁻¹(x)·BC. It is a group endomorphism of Q with
  image Q0 = K/BC of index 2 and kernel ⟨ξ⟩, ξ = f(w)C (order 2).
  For x ∈ N with g = xC, the element x' := f⁻¹(x) ∈ M acts on I as φ(g)
  (B, C act trivially on I).

Write V = Ω1(I) (an F2[Q]-module, V ≠ 0), and for a unipotent operator h on a
finite F2-space U let d(h,U) = min{k ≥ 0 : (h−1)^k U = 0} (nilpotency index).

## 1. Lemma X (ξ moves Ω1(I))

**Lemma X.** In every a = 1 row, ξ acts non-trivially on V = Ω1(I).

*Proof.* f restricts to an isomorphism B → C carrying the conjugation action of
w on B to that of f(w) on C; hence C_C(f(w)) = f(C_B(w)) = f(I), and so
|Ω1(C_C(f(w)))| = |Ω1(I)| = |V|.
On the other hand C_C(f(w)) contains:
* V^{f(w)} = {v ∈ V : v^{f(w)} = v} (as V ≤ I ≤ C);
* w itself: w ∈ C0 ≤ C, and f(w) ∈ N = C_P(w), so w commutes with f(w).
Since w ∉ I (if w ∈ I ≤ B then, B being abelian, C_B(w) = B ≠ I) and C is abelian, ⟨V^{f(w)}, w⟩ is elementary
abelian of order 2|V^{f(w)}| inside Ω1(C_C(f(w))). Thus
2|V^{f(w)}| ≤ |V|, i.e. f(w) — equivalently ξ = f(w)C — does not centralise V. ∎

*Remark.* Only the case g = ξ is used below.

## 2. Lemma Y (layer bound)

**Lemma Y.** For every g ∈ Q: d(g,V) ≤ d(φ(g),V) + 1.

*Proof.* Pick x ∈ N with xC = g and put x' = f⁻¹(x) ∈ M. Write Ω1B, Ω1C
additively. Since f(b^{x'}) = f(b)^{x}, f : Ω1B → Ω1C intertwines x' and x, so
d(x', Ω1B) = d(x, Ω1C) ≥ d(x, V) = d(g, V)  (V ≤ Ω1C is x-invariant, I ⊴ P).
For b ∈ Ω1B, (x'−1)b = [b,x'] ∈ [B,P] ≤ I and has order ≤ 2 (B abelian), so
(x'−1)Ω1B ⊆ V. On V, x' acts as φ(g). Hence for k ≥ 0
(x'−1)^{k+1} Ω1B ⊆ (φ(g)−1)^k V,
which is 0 for k = d(φ(g),V). So d(g,V) ≤ d(x',Ω1B) ≤ d(φ(g),V)+1. ∎

(No hypothesis on ε, α/β is used. The same argument works on each layer
V_j = Ω1(I) ∩ 2^{j−1}I, but V suffices.)

## 3. Corollary Z (cyclic Q impossible at a = 1)

**Lemma Z0 (F2 fact).** Let h be unipotent on an F2-space U, u odd. Then
d(h^{2u},U) = ⌈d(h,U)/2⌉, and (h−1)^4 = 0 implies h^4 = 1.

*Proof.* Over F2, h^{2u} − 1 = (h^u − 1)^2 = (h−1)^2 · s^2 with
s = 1 + h + … + h^{u−1} = u·1 + (nilpotent) = unit (u odd), s commuting with h.
So (h^{2u}−1)^k = 0 ⇔ (h−1)^{2k} = 0. Also h^4 − 1 = (h−1)^4. ∎
(Screened in GAP, see header.)

**Corollary Z.** Let X ≤ Q be cyclic with ξ ∈ X, φ(X) ≤ X and |X| ≥ 8. This is
impossible in any a = 1 row. In particular **Q is not cyclic** in
`aOne_alpha_eps0`, `aOne_alpha_eps1`, `aOne_beta`.

*Proof.* X = ⟨q⟩. φ|_X : X → X has kernel ⟨ξ⟩ (order 2), so its image is the
unique index-2 subgroup ⟨q²⟩ of X, whence φ(q) = q^{2u} with u odd. Let
d = d(q,V). By Lemma Y and Lemma Z0, d ≤ ⌈d/2⌉ + 1, so d ≤ 3, so q^4 acts
trivially on V. As |X| ≥ 8, ξ = q^{|X|/2} ∈ ⟨q^4⟩ acts trivially on V,
contradicting Lemma X. For X = Q: Q cyclic ⇒ φ(Q) = Q0 ≤ Q, ξ ∈ Q, |Q| = e ≥ 8. ∎

Consequences/notes.
* This repairs the review-rejected L5 §4 (which only controlled the f-image);
  the new ingredient is that Lemma Y compares g with φ(g) on the *same* module V.
* For `aOne_alpha_eps1` there is also the independent L5 §5.2 first paragraph
  (ε non-zero on Q0 forces Q non-cyclic), which the L5 review did not reject;
  Corollary Z makes the cell independent of it.
* Every φ-stable cyclic subgroup containing ξ (e.g. a cyclic verbal/characteristic
  subgroup containing ξ, such as ℧_k(Q) when cyclic and ∋ ξ) has order ≤ 4.

## 4. What does not close (honest residual)

* **Q non-cyclic, a = 1 (three rows).** Lemma Y is vacuous when exp(Q) ≤ 4 acts
  with d ≤ 2 (e.g. elementary abelian Q: d(g,V) ≤ 2 always). Lemma X alone gives
  no contradiction. The L5 §5.1/§5.4/§5.5 arguments were rejected and are NOT
  reused here. Iterating Lemma Y gives d(g,V) ≤ d(φ^k(g),V) + k for the
  endomorphism φ (image chain stabilises at a φ-automorphic subgroup R), which
  constrains elements of large order but does not close the cell.
  Constraints any surviving configuration must satisfy (useful for a YES
  witness search): Q non-cyclic of order e ≥ 8; every φ-stable cyclic subgroup
  through ξ has order ≤ 4; ξ moves Ω1(I); for β, Q faithful on Ω1(I).
* **aLarge_Q_noncyclic.** Untouched (C_B(w) = I fails for a > 1, so Lemma X does
  not transfer directly; the accepted aLarge_Q_cyclic argument stays as is).

## 5. New sub-cell split proposed for CASETREE

```
aOne_alpha_eps0  = aOne_alpha_eps0_Qcyclic [CLOSED, Cor Z] ∪ aOne_alpha_eps0_Qnoncyclic [OPEN]
aOne_alpha_eps1  = aOne_alpha_eps1_Qcyclic [CLOSED, Cor Z] ∪ aOne_alpha_eps1_Qnoncyclic [OPEN]
aOne_beta        = aOne_beta_Qcyclic       [CLOSED, Cor Z] ∪ aOne_beta_Qnoncyclic       [OPEN]
aLarge           = aLarge_Q_cyclic [CLOSED L5] ∪ aLarge_Q_noncyclic [OPEN]
```
Further optional refinement of the Qnoncyclic cells: "∃ φ-stable cyclic X ∋ ξ
with |X| ≥ 8" is CLOSED by Corollary Z; the complement stays OPEN.

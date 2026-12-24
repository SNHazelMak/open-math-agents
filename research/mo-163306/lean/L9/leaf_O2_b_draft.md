# L9 — leaf_O2, uniform-proof attempt (generator b)

**Status: NOT a whole-leaf closure.**
This document proves one uniform obstruction, Lemma SQ ("square chain").
- Lemma SQ recovers every O2 cell closed so far: L7 §2, L7 §7.2 with k=1, and L6 §8.
- It also closes a new sub-branch of every residual cell, namely "an admissible start exists" (§4).
- All four L7 residual cells reduce to one common sub-branch, **NS (no admissible start)**. NS stays open.
- §5 gives a necessary condition on NS that comes from descent.

Notation and inputs are as in `lean/L7/leaf_O2_draft.md` §1, with the repairs from `lean/L7/leaf_O2_review.md` applied:
- right conjugation, [a,g] = a⁻¹a^g;
- H = H_P, A = H_D, F = H_N, C = Z(H);
- f(gF) = α⁻¹(g)H, with kernel ⟨ξ⟩ and image Q_0 = K/H;
- L_i = ker f^i, with stationary index l;
- V_0 = N and V_i = α(D∩V_{i−1});
- k is the contact gap, E is the colour pair, and b is the scalar of §7.1.

No do-not-cite item is used.
The only cosci input is `cosci/c5L8/test2/report.md` cut 4. It is used only in remark 4.3, and nothing below depends on it.

## 1. Facts used

- (F1) **Lemma A** (CASETREE §1). x ∈ N∖K implies x² ∈ K∖M. Even elements of N have square in D.
  - GAP: 400 Case-2 markings of order 32, 0 failures (`leaf_O2_b_check.g` / `.out`).
- (F2) **Commutator square identity.** Let s² = 1 and let c = [s,v] commute with s and v. Then (vs)² = v²c.
  - Proof: (vs)² = v·s v s = v·v[v,s] = v²[v,s], and [v,s] = [s,v]⁻¹ = c, because c is an involution or 1 here.
  - GAP: 212 512 pairs, 0 failures.
- (F3) **Branch facts of leaf O2** (L7 §1):
  - H ≤ K and H ≰ N;
  - α(D∩V_{i−1}) = V_i;
  - f(v_{i+1}F) = d_iH whenever v_{i+1} = α(d_i);
  - L_i ≤ Q_0 for i < l, and L_l ∩ Q_0 = L_{l−1}.
- (F4) **Least-witness / CD.** Any α-stable normal J ≤ D with the same intrinsic value in the three G_v contradicts minimality (descent criterion).

## 2. Lemma SQ (uniform square chain)

**Lemma SQ.** Assume all of the following.
- V ≤ N and α(D∩V) ≤ V.
- s ∈ (V∩H)∖D is an involution, and s is even.
- [s,V] ≤ ⟨σ⟩, where σ is a central involution of V.
- α^i(σ) ∈ D for 0 ≤ i ≤ l−1.
- There is v_1 ∈ V with v_1F = ξ (a *start over ξ*) and v_1² = 1.

Then the leaf hypotheses give a contradiction.

*Proof.* Define v_i inductively for i = 1,…,l, keeping three invariants:
- (a) v_i ∈ V;
- (b) v_iF ∈ L_i∖L_{i−1};
- (c) v_i² ∈ Σ_i := ⟨α(σ),…,α^{i−1}(σ)⟩ ≤ D.

Each invariant is checked as follows.
- Exactly one of v_i, v_is lies in D, because sD = t²D (s is even and not in D) and v_i ∈ N ⊆ D ∪ t²D (F1). Call it d_i.
- (a): v_{i+1} := α(d_i) lies in V by the hypothesis on V.
- (c): by (F2), d_i² ∈ v_i²⟨σ⟩ ⊆ ⟨σ,Σ_i⟩, so v_{i+1}² = α(d_i²) ∈ Σ_{i+1}. All these generators are in D for i+1 ≤ l.
- (b): f(v_{i+1}F) = d_iH = v_iH, since s ∈ H. Hence v_{i+1}F ∈ f⁻¹(v_iF·F/F), which lies in L_{i+1}∖L_i by (b) for i.

At i = l, (b) and F3 give v_lF ∉ Q_0, so v_l is odd. Lemma A then gives v_l² ∈ K∖M. But (c) gives v_l² ∈ D ⊆ M, a contradiction. ∎

**Corollary (uniformity).** Lemma SQ, with the choices below, is exactly the closing step of each earlier argument.

| earlier closure | V | s | σ | start |
|---|---|---|---|---|
| L7 §2, plane exterior | V_j | exterior plane involution | b | tight lift of ξ |
| L7 §7.2, k=1 | V_j | s ∈ W_{j+1} (§7.1) | b | lift of ξ in V_j |
| L6 §8 | V_1 | x-coloured involution | E-scalar | ξ-lift |

In each row the hypothesis α^i(σ) ∈ D for i < l comes from α^i(E) ≤ [C,L_i] ≤ C ≤ D (L7 §1, (9)).

## 3. Why k ≥ 2 is different: the Start Lemma

**Lemma ST.** Let j be the first contact and k ≥ 2 the gap.
1. V_{j+k−1} contains no element over ξ.
2. V_{j+k−1} contains an element over L_k∖L_{k−1}.

*Proof.*
1. D*_{j+u} = V_{j+u}F/F avoids L_u. Also F_iA/A = hA for i ≥ j. So xA∩F_{j+k−2} = ∅, and pulling back through α excludes ξ from V_{j+k−1}F/F (L7 §7.1, first paragraph).
2. Dimension count in Q. Each step V_i → V_{i+1} loses at most one Q-dimension (one colour), and between contacts the lost dimension is the one detected by f. ∎

So for k ≥ 2, Lemma SQ cannot be run from ξ. It can be run from level k, but the square of the start must then be controlled. The modified statement is the following.

**Lemma SQ_k.** Keep the hypotheses of Lemma SQ except the start, which becomes:
- v_k ∈ V with v_kF ∈ L_k∖L_{k−1};
- v_k² ∈ Z, where Z ≤ D satisfies α^i(Z) ≤ D for 0 ≤ i ≤ l−k.

Then there is a contradiction.

*Proof.* Same induction from i = k, with invariant (c) replaced by v_i² ∈ α^{i−k}(Z)·Σ_i. ∎

Call such a v_k an **admissible start**.

## 4. Refinement of the residual cells

Each L7 residual cell X ∈ {R1.3, alt1, alt2, alt3} splits exhaustively as X = X^adm ⊔ X^NS:
- X^adm: an admissible start exists for some Z ⊆ ⟨b⟩·α-stable part of D. Typical choices are Z = ⟨b⟩·S_A or Z = ⟨b⟩·Y with Y α-stable.
- X^NS: no admissible start exists.

**Proposition 4.1.** X^adm is closed for every X.
- R1.3: (V,s,σ) = (V_{j+k−1}, the §7.1 exterior involution, b = p).
- alt2 (whole-plane support, b ∈ E): the same triple.
- alt1: σ = b with E = ⟨c,b⟩.
- alt3: σ = the scalar on the tight line.

*Proof.* The hypotheses of Lemma SQ_k are checked as follows.
- s ∈ W_{j+k} ⊆ H is exterior, so s ∉ D and s is even (L7 §7.1).
- [s,V_{j+k−1}] = ⟨b⟩ is central, by the scalar action on the h-line (L7 §7.1, review repair §6.1).
- α^i(b) ∈ D for i ≤ l, because b ∈ E and α^i(E) ≤ C.
- α^i(Z) ≤ D holds by the choice of Z.

Lemma SQ_k then gives the contradiction. ∎

**Remark 4.2 (alt3, l=2).** Condition (17) of L7 §7.4 is used only to place the tight-line scalar in E. With it, Proposition 4.1 applies verbatim.

**Remark 4.3 (sources of admissible starts).** Two facts generically put squares of even elements of N into A:
- P' ≤ A and Q is elementary;
- y_0 kills squares in the plane case.

By test2 cut 4, [U,P] ≤ R and S ≤ E_N. Together these give an admissible start whenever the level-k lift can be chosen inside U_{j+k−1}·⟨b⟩.

## 5. The NS sub-branch: a necessary condition from descent

Assume X^NS. Define J := S_* + 𝒫 + Y, where:
- S_* = S_A⟨a,b⟩;
- 𝒫 = Σ_{i=1}^{l} α^i(E);
- Y is the largest α-stable subgroup of D that is normal in P.

Properties of J:
- J is intrinsic, normal and ≤ D.
- α⁻¹(𝒫) ⊆ S_* + 𝒫.
- By F4, J cannot be α-stable, so α^{l+1}(E) ⊄ J.
- In the line case (z_i = α^i(z), z_k = p, Π_i = ⟨z_i, z_{i+k}⟩), J ⊇ ⟨z_0,…,z_{l+k}⟩ + S_A + Y. Hence **z_{l+k+1} ∉ J**.

If, in addition, the level-k lift had its square in J, it would be an admissible start with Z = J ∩ α⁻¹-closure, and §4 would apply. So the residual configuration must satisfy both:
- (NS-1) z_{l+k+1} ∉ S_A + ⟨z_0,…,z_{l+k}⟩ + Y;
- (NS-2) every level-k lift v ∈ V_{j+k−1} has v² ∉ J.

I could not refute (NS-1) and (NS-2) together. Generic tracking only puts v² into U-type subgroups whose α-image projects onto hA, and that is not contained in D.

## 6. Table: L7 residual cells → status

| L7 residual cell | closure here | open remainder |
|---|---|---|
| R1.3 (q=2, commuting transport, n≥l≥3, E=⟨z,p⟩, k=l or 2≤k<l/2) | R1.3^adm by Prop 4.1 (σ=p) | R1.3^NS: (NS-1)+(NS-2) in the line case |
| Plane alt1 (q=4, interior contact, colour c, odd-square line b,c, no max projects, 1≤k≤l) | k=1: Lemma SQ (L7 §7.2 row); k≥2 adm: Prop 4.1 | alt1^NS, k≥2 |
| Plane alt2 (whole-plane support, b∈E, l≥3, 2≤k≤l) | alt2^adm: Prop 4.1 | alt2^NS |
| Plane alt3 (b∉E, one tight line, k≥2, (17) if l=2) | alt3^adm: Prop 4.1 + Rem 4.2 | alt3^NS |

**Net:** none of the four cells is closed in full, so the leaf stays open.
The whole leaf now reduces to the single uniform statement "**an admissible start exists**" (equivalently, ¬NS) for k ≥ 2.

Caveat for alt1 with k=1: Lemma SQ needs a start with v_1² = 1. My attempt to build an involution in xA∩F' needed [u_1,u_2] ∈ ⟨b⟩, which is unproved. alt1 is therefore listed as k=1-closed only if the L7 §7.2 square induction applies there. The L7 review says it does for the line case, but not for the plane-without-projecting-maximum case. **Treat alt1 with k=1 as open as well.**

## 7. GAP controls

`leaf_O2_b_check.g` reports 0 failures for both checks:
- identity (F2): 212 512 tests;
- Lemma A / even squares in D (F1): 400 Case-2 markings of order 32.

These are sanity checks only. The open NS branch has no small model: the leaf requires |P| ≥ 8192 (T4).

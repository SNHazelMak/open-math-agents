# xcut (cross-leaf unifier), round L6: draft

**Status: FAILED to close a residual cell.** I obtained two proved results:

- **Lemma X**, a uniform exponent–weight bound. It is valid in every leaf where a 2-group acts faithfully on an abelian 2-group with every involution of fixed index ≥ 4. It turns the old cyclic exclusions into a uniform constraint on noncyclic quotients, and so adds a constraint to the noncyclic cells. It closes no cell outright.
- **Theorem O**, a local obstruction screened in GAP. For every noncyclic quotient order that is still open, the full set of *local* constraints in the O4 equal-weight cells has explicit models. These constraints are faithfulness, the strict weight bound on every intermediate subgroup, and the total index. So any lemma closing EE2l, EE3l, or the corresponding noncyclic cells of equalMixed must use non-local input: transport along lines, the paired exit, or the C-side and J-side data.

Notation follows L2/leaf_O4_draft.md: H = H_M, J = H_N, B = K_M = Z(H), C = K_N = Z(J), F = H∩D, L = J∩D, X = H∩J, I = B∩C, q = [B:I] = 4a. Write Q = L/X.

## 1. Lemma X (exponent–weight bound)

**Lemma X.** Let a finite 2-group Q act faithfully on a finite abelian 2-group V, and suppose every involution of Q has fixed index [V:C_V(s)] ≥ 4. Then every g ∈ Q of order 2^m satisfies

  [V : C_V(g)] ≥ 2^{2m−1}   (m ≥ 1),

and therefore exp(Q)² ≤ 2·[V : C_V(Q)].

*Proof.*
- V is abelian and g acts as an automorphism. So v ↦ v^{-1}v^g is a homomorphism V → V with kernel C_V(g) and image [V,g]. Hence |[V,g]| = [V:C_V(g)]. Write V_i = (g^{2^i} − 1)V, so that |V_i| = [V : C_V(g^{2^i})].
- For m = 1, the claim reads [V:C_V(g)] ≥ 2, which is implied by the hypothesis ≥ 4.
- For m ≥ 2, the element s = g^{2^{m−1}} is a nontrivial involution of Q, nontrivial on V by faithfulness. By hypothesis |V_{m−1}| = [V:C_V(s)] ≥ 4.
- The norm bound of L4b/leaf_O4_equalEven_draft.md §3 (accepted in the L4d review and used there for the cyclic exclusion) then gives |V_0| ≥ 2^{2m−1}.
- Finally, C_V(Q) ≤ C_V(g), so 2^{2m−1} ≤ [V:C_V(Q)]. Take g of order exp(Q). ∎

**The hypotheses hold in the O4 equal-weight leaves** (V = B, Q = L/X):
- **Faithfulness:** C_P(B) = H and L∩H = X.
- **Involution fixed index ≥ 4:** this is the strict weight bound [B:C_B(Y)] > [Y:X] for X < Y ≤ L, applied with [Y:X] = 2. Fixed indices are powers of 2, so > 2 means ≥ 4. This is the same fact used for "the last involution has fixed index at least four" in L4b §3.

**Consequences.** Lemma X splits the noncyclic cells by the exponent of Q. The resulting constraints are:

| Cell | Data | Constraint from Lemma X |
|---|---|---|
| **EE2l, EE3l** (equalEven) | [B:C_B(L)] = [B:I] = 4a, \|Q\| = 2a | exp(L/X)² ≤ 8a = 4\|Q\| |
| equalMixed, noncyclic L/X | C_B(L) = IU, \|Q\| = a | exp(L/X)² ≤ 2[B:IU] ≤ 8a |
| C side (both leaves) | F/X acting on C, using C_C(F) = IW and P−J of fixed index ≥ 4 | exp(F/X)² ≤ 2[C:IW] |

For EE2l and EE3l this means:
- a = 4: exp ≤ 4;
- a = 8: exp ≤ 8, so no element of order 16;
- in general exp(L/X) ≤ 2^⌊(log₂a + 3)/2⌋. In the cyclic case exp = |Q| = 2a, and the bound 4a² ≤ 8a forces a ≤ 2. This recovers L4b §3(1) as the special case.

**Cells closed: none.** No residual cell is defined by an exponent condition that Lemma X violates. EE2l and EE3l are refined to "exp(L/X)² ≤ 8a". The equalMixed residuals (EM-ext-res, EM-ker-conf, EM-ker-mov) are defined by T, d_0 and c, not by L/X, so Lemma X only adds a constraint to them.

## 2. Theorem O (local obstruction; GAP-screened)

**Local constraint set LC(Q).** A faithful action of Q on an abelian 2-group V such that:
- (i) [V:C_V(S)] ≥ 2|S| for every nontrivial subgroup S ≤ Q. This is the strict weight bound with Y = SX.
- (ii) [V:C_V(Q)] = 2|Q|. This is [B:I] = 4a = 2[L:X] in equalEven.

Item (ii) is the exact numerical situation of EE2l/EE3l. With "≤" in place of "=" it also covers the equalMixed form [B:IU] ≤ 4a.

**Theorem O.** LC(Q) has a model with V elementary abelian, of dimension n as listed, for each of the following groups:

| Q (IdGroup) | exp | n |
|---|---|---|
| C2² [4,2] | 2 | 4, 5 |
| C4 [4,1] | 4 | 4, 5 |
| C4×C2 [8,2] | 4 | 6, 7 |
| D8 [8,3] | 4 | 5, 6 |
| C2³ [8,5] | 2 | 6, 7 |
| [16,3] | 4 | 6, 7 |
| [16,4] | 4 | 6 |

The C4 entry is the cyclic a = 2 case, which L4b §3 kills by non-local means. Every other entry is a noncyclic case that is still open. Explicit C2³ generators on F2^6, from a GAP hit, acting on row vectors v ↦ v·g (the action the scripts test):
- a = I + E_{1,3} + E_{4,6};
- b = I + E_{1,3} + E_{1,5} + E_{2,6} + E_{4,6};
- c = I + E_{1,3} + E_{1,4} + E_{1,6} + E_{2,5} + E_{2,6} + E_{3,6} + E_{4,6}.

Here E_{i,j} is the matrix unit. Check: codim C_V(Q) = 4, every order-4 subgroup has codim ≥ 3, and every involution has codim ≥ 2.

*Proof of Theorem O.* Each model is checked directly. The scripts are:
- L6/xcut_local.g: random subgroups of a Sylow 2-subgroup of GL(n,2), n ≤ 7. Each run takes under 3 min.
- L6/xcut_c23b.g: commuting-involution triples; 45 hits at n = 6 and 191 at n = 7, with no hit at n = 5.

For each model the scripts compute the rank of the stacked matrices (g − 1) over the generators of every subgroup-class representative. ∎

**Consequence (what a closure must use).**
- In EE2l and EE3l, the data that can be expressed in terms of (Q, B) alone are consistent for every noncyclic Q of order 8, including all three abelian ones and D8, and for at least two groups of order 16. So no norm-type or weight-type lemma closes them.
- The data a closure must use is one of:
  - the paired first exit of §2 of the equalEven and equalMixed drafts (Y_M = XA_-, Y_N = XA_+, transposed pairings, no orbit of length 2 of Y_N on E);
  - the simultaneous action of F/X on C under the J-side rule (fixed index ≥ 4 on C for P−J);
  - the line transports, using C_P(E) = X and C_P(X) = E.
- The C2² example from the L6 exploration (F2^5) shows the same thing for the a = 2 cells EE2s, EE2t and EE3s.

## 3. Residual cells after xcut

All residual cells listed in CASETREE "## L5 results" remain open. The only change is the refinement:
- **EE2l / EE3l:** add the constraint exp(L/X)² ≤ 8a (Lemma X). The local data are consistent (Theorem O).
- **equalMixed noncyclic L/X; C side in both leaves:** add exp(L/X)² ≤ 2[B:IU] and exp(F/X)² ≤ 2[C:IW].
- **O6 s1_eq (E4c-nc, E2b, E2d) and s1_strict (S2-full, S4b-full):** Lemma X applies whenever the acting quotient (H/A on E, respectively T_0/U) is faithful with involution fixed index ≥ 4. I have **not** checked these hypotheses in the O6 notation, so I claim nothing there.

## 4. Suggested direction (non-local)

Theorem O says the missing input must couple B and C. A natural candidate: Y_N = XA_+ ≤ L with A_+ = ψ(E) abelian, so Y_N/X is an abelian section of Q. By (i), its fixed index on B is ≥ 2p (p = [Y_N:X]). Meanwhile its fixed index on C is controlled through ψ by the action of Y_M on B. Combining these two weights with [B:I] = [C:I] = 4a could bound p against a. This was not completed.


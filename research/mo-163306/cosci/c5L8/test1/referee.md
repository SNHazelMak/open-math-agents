# Referee report: H5 (full-frame reduction), c5L8/test1

The referee is adversarial and from a different model family than the author. All of my scripts and outputs are in `referee\`.

## 0. Bottom line

* **The hypothesis H5 (Lemma FF) is false.** The author reached the same conclusion and refuted both parts. I confirmed all three refutations independently with my own code:
  * R1 (frame parity) is refuted at order 512 and at order 8192.
  * R2′ (edge isolation) is refuted at order 2^17.
* **No witness.** The best evaluator scores are 20, 10 and 10, and all three candidates are deliberately counterexamples to FF, not to the MO question.
* **Leaves closed: 0/11. Named residual cells closed: none.** The report states this honestly.
* **The new positive content is modest but correct:**
  * the central-involution lemma and its consequence "at most one extra matching frame vertex" in the 10 rank-one leaves;
  * the quotient cut and cuts 1, 3 and 4;
  * the transfer dichotomy;
  * the inversion bound.

  None of it closes a leaf.
* **Overall verdict: accept.** This is the best verdict among the new nontrivial claims: the counterexamples to the proposed lemma and the frame-vertex bound. As a hypothesis for closing leaves, H5 is a dead end.

## 1. Mechanical screen

### 1.1 Evaluator

The files `referee\evaluate.ps1` and `referee\evaluate.g` are byte-identical copies of `evolve\evaluate.ps1` and `evolve\evaluate.g`; their hashes equal the author's copies. Results are in `referee\eval_all.out`:

| candidate | order | score | reason |
|---|---|---|---|
| cand_512.g | 512 | 20 | |P| < 8192 band |
| cand_frame.g | 8192 | 10 | d(P) > 5 |
| cand_isolation.g | 131072 | 10 | d(P) > 5 |

These match the author's numbers. None of them is a witness, and none was intended to be one.

### 1.2 Independent confirmation of the counterexamples

I did not reuse `verify*.g`, `cert.g` or `isocert.g`. I rebuilt each group and re-derived the frame with `NormalSubgroups(P/D)`. In Q = P/D ≅ C4×C2², the complements X with Q/X ≅ C2² and X∩(M/D) = 1 are exactly the four cyclic groups ⟨(1,v)⟩, so the frame really has four vertices.

* **Order 512, `referee\check512.g` / `check512.out`.**
  * The pc presentation is confluent (IsConfluent on the rewriting system), and the permutation representation has order 512.
  * Case 2 holds, and the frame has 4 vertices.
  * M ≅ N ≅ SG(128,184).
  * The other frame vertices are C_v = SG(128,478), SG(128,182) and SG(128,458), so none is isomorphic to M and k = 0 is even.
  * The star edges are G_v = SG(256,1130), SG(256,10314) and SG(256,1128). They are not pairwise isomorphic, so this is not a witness.
  * d(P) = 4.
  * **R1 is refuted.**
* **Order 8192, frame example, `referee\models2.g` / `models2.out`.** This uses an affine-matrix model.
  * Case 2 is valid, and there are 4 frame vertices.
  * An explicit M → N map, checked with IsBijective and the homomorphism test, proves M ≅ N.
  * The derived orders are |M′| = |N′| = 8 and |C_v′| = 16, 16, 32, so no C_v is isomorphic to M and k = 0.
  * The Ω1Z orders give the same separation: 32, 32 for M, N and 16, 16, 8 for the C_v.
  * d(P) = 6.
  * **R1 is refuted again.**
* **Order 2^17, isolation example, `referee\models2.g`.**
  * Case 2 is valid, and there are 4 frame vertices.
  * The explicit maps M → N, M → C_x and G_x → G_xy are bijective homomorphisms.
  * The derived orders are:

    | group | M | N | C_x | C_y | C_xy | G_x | G_y | G_xy |
    |---|---|---|---|---|---|---|---|---|
    | derived order | 64 | 64 | 64 | 32 | 32 | 128 | 64 | 128 |

  * So exactly one extra vertex, C_x, is isomorphic to M, and its edge G_x is isomorphic to G_xy.
  * **R2′ is refuted.**
  * d(P) = 8, and G_y ≇ G_x, so this is not a witness.

(`referee\models.g` was a first attempt. Its 2048-order IsomorphismGroups call was too slow and is superseded by `models2.g`.)

### 1.3 Independent FF screen on small orders

`referee\ffscreen.g` independently enumerates all Case-2 markings (M, N) with M ≅ N, using IdGroup, over all groups of the given order. For each marking it records k = #{v : C_v ≅ M} over the four frame vertices and the R1 and R2′ failures. Results are in `referee\ffscreen.out`:

| order | Case-2 markings | k-distribution [1,2,3,4] (counting C_0 = N) | R1 fail | R2′ fail |
|---|---|---|---|---|
| 32 | 80 | [0,0,0,80] | 0 | 0 |
| 64 | 568 | [0,40,0,528] | 0 | 0 |
| 128 | 5996 | [0,1260,0,4736] | 0 | 0 |

The marking counts and k-distributions agree exactly with the author's `small.out`. I did not re-run the order-256 FF screen (53,190 markings). That screen depends on the archived PAIR lists and on the author's `ff.g`, which uses IdGroup and looked correct on reading. I accept it as a computation. It only shows that the counterexamples first appear at order 512, and it has no bearing on any leaf.

## 2. Line-by-line assessment of the proofs

Notation follows CASETREE: D = M∩N, N0 = D⟨t²⟩, S = S_D = B(D), W, U, R, and r, d, s.

### 2.1 "Central involutions cannot leave D at any vertex"

**First half.** Suppose z ∈ N0 − D is an involution centralizing D.

* Every involution of N outside D lies in N0 − D, because N/D ≅ C4. It is therefore z times an involution of D. Hence T(N) = T(D) × ⟨z⟩.
* By the kernel isomorphism, |T(M)| = |T(N)| = 2|T(D)|. Since T(M)∩D ⊇ T(D) and [T(M) : T(M)∩D] ≤ 4, B(T(M)) contains an element of order at most 2 outside D. The counting is right.
* That element centralizes W ≤ T(D). But every element of M − D moves W when d ≥ 1, by L3, and W ≤ D. This is a contradiction.

The argument is **correct**. It is, however, essentially the argument of c4/test3 H3.1 and of L6(b) equalMixed §4 (1): "an x ∈ V_N − D would give T(N) = T(D)×⟨x⟩ …". The only generalisation is that the hypothesis "z ∈ B(N)" is weakened to "z centralizes D". The author acknowledges the H3.1 source. I score this half as essentially known.

**Second half (the new part).** In the r = d = s = 1 leaves:

* S_D = R⟨u, w⟩ and a = [u, t] ∈ R − 1.
* The map v ↦ b_v = [w, m_v] is injective and additive into R.
* Hence B(C_v) = R⟨uw⟩ if a = b_v, and R otherwise.
* Meanwhile B(M) ⊇ U and |U| = 2|R|. So C_v ≅ M is possible for at most one v ≠ 0.

I recomputed the commutators of u and w with t·m_v and agree. **Correct and new.** Consequence: in the ten rank-one leaves, "full frame" (k = 4) is impossible outright. Any FF-type reduction for those leaves is therefore excluded, rather than merely unproven. This is a useful negative structural fact.

### 2.2 Cut 1 (E_{G_v} ≤ E_N ≤ I, E_M ≤ I)

* C_P(W) = N because every nonzero direction moves W.
* E_X ⊇ … is contained in C_P(W) whenever W ≤ T(D) ≤ T(X).
* An element of E_N outside D would split T(N) as in 2.1.

**Correct.**

### 2.3 Cut 2 (quotient cut)

* F4 supplies exterior involutions e_v ∈ G_v − N for each line. Their images in P/J lie in K/J. The cyclic quotient P/M ≅ C4 forces this: an involution maps to an element of order at most 2 in C4, hence into K = MΦ(P) modulo M.
* Since K/D = (M/D) × ⟨t²D⟩, each e_v maps to m_v or m_v·t² modulo D. In the second case, multiplying by the central involution (which maps to t² modulo D) gives an involution in M − D in direction v.
* This gives involutions of M/J representing all three directions of M/D. Together with "D/J generated by involutions", M/J is generated by involutions, while N/J maps onto C4.

**Correct.** It needs the minimum-witness hypothesis only through F4, which is accepted. The forced-escape remark is an accurate description of a test, not a theorem.

### 2.4 Cut 3

* J = C_P(L) = C_D(L) is normal and f-stable, using equal orders under f.
* If [L, P] ≤ S, then every d ∈ D acts on L with (d − 1)² = 0 and (d − 1)(d′ − 1) = 0, so D/J is elementary.
* Over F_2, (t − 1)² = t² − 1. Its image lies in R, and it kills L∩S. So it commutes with every g − 1 and squares to 0. Hence t²J is a central involution in N0/J − D/J.
* Cut 2 then applies.

**Correct.**

### 2.5 Cut 4 and the "I > S" bullets

* **r = 1.** The facts [S, P] ≤ R and S ≤ E_N are fine.
* **O2 (r = 2).** The claim [W, P] ≤ R is fine. The argument for [U, P] ≤ R relies on CD "common maximum" statements: B ≤ H, C ≤ K_M, [K_M : C] = [H : B] = 4, and "adjoining x to B and pairing with fixed points would meet or exceed the maximum". These are stated tersely and not fully justified from F15–F17 and c3 H5.5–6. In particular, the index claim [K_M : C] = 4 and the "larger first entry" comparison should be written out. **Minor gap.** Nothing downstream closes a cell, so the gap costs nothing.
* **"I > S when s = r".** I = S would give E_N = E_M = S by cut 1 and equal orders, contradicting cut 3 for L = S. **Correct.**
* **Bullet 1 (T(M) ≤ D).** T(M) = T(N) = T(D), so I is common and cut 3 gives [I, P] ⊄ S, hence [I : S] ≥ 4. **Correct.**
* **Bullet 2 ([I : S] = 2).** The derivations E_N = S, [I : E_M] = 2, E_{G_v} = U and Df(D) = N are **correct**. The "Df(D) = N" step duplicates reasoning already in the L7 drafts.

### 2.6 Transfer dichotomy

* The statement "[A, B] = ⟨[x, y]⟩" is false in general, because J may be nonabelian. What holds, and what is later used, is [x, B] = ⟨[x, y]⟩ (similarly [A, y]). **Minor slip, harmless.**
* The imbalance formula, the bound "at least d/2 involutions in each G_i − N", and the consequence D′ ≤ A are **correct**.
* Value: this gives a distinguished direction, but it closes no cell.

### 2.7 Inversion bound

* [K : T(P)] ≥ |2D̄| is **correct**.
* The surjectivity of β on D is correct; it is the same Df(D) = N argument again.
* The report states its limitation honestly.

### 2.8 Conditional full frame

The report states this as a conjecture with no proof, and by 2.1 it is in fact false for the ten rank-one leaves. More precisely, under the rank-one data, k ≤ 2. So "full frame under minimum-witness hypotheses" can hold there only vacuously, that is, only if those leaves have no minimum witness at all. As a route to closing leaves it is therefore circular. **no_proof** (and in effect a dead end).

## 3. Leaf accounting

* Whole leaves closed: **0/11**.
* Residual cells closed outright: **none**. This includes EE2s-fix/move, O7.IIb-3 and E2d-I/II; the report admits that none is eliminated.
* Gained necessary conditions in the 10 rank-one leaves:
  * k ≤ 2 frame vertices isomorphic to M;
  * I > S;
  * [I : S] ≥ 4 if T(M) ≤ D;
  * the constraints of the [I : S] = 2 bullet.
* None of these matches a recorded residual cell exactly.

## 4. Verdicts

| claim | verdict | reason |
|---|---|---|
| R1 | accept | The counterexamples at orders 512 and 8192 were independently rebuilt and checked; the frame complement C_v ≇ M for all v ≠ 0. |
| R2prime | accept | The order-2^17 affine model was independently checked with explicit bijective homomorphisms M→N, M→C_x and G_x→G_xy. |
| FF-screen | accept | Orders 32, 64 and 128 agree exactly with my independent enumeration (§1.3). The order-256 archive was not re-run but looks sound. Evidentiary only. |
| central-involution | accept | Correct. The first half is essentially c4/test3 H3.1 and L6(b) equalMixed (1). The new "at most one extra vertex" bound for r = d = s = 1 is correct, though it closes no leaf. |
| quotient-cut | minor | Cuts 1–3 and the I > S bullets are correct. The O2 [U, P] ≤ R step in cut 4 needs the CD-maximum argument written out. |
| transfer | minor | Correct except that [A, B] = ⟨[x, y]⟩ should be [x, B] = ⟨[x, y]⟩. The slip is harmless. |
| conditional-full-frame | no_proof | Conjectured only. By the author's own bound k ≤ 2 in the rank-one leaves, it holds there only vacuously, so it cannot be a reduction step. |

**Overall verdict: accept.** The refutation of FF and the correct new structural lemmas are sound. H5 as a leaf-closing strategy is a dead end, and no leaf or cell is closed.

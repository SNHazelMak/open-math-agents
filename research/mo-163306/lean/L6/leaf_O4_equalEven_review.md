# Review: `lean/L6/leaf_O4_equalEven_draft.md` (L6 adversarial verifier)

## Verdict: **accept** for the one claimed closure. The leaf is NOT closed.

The draft says plainly that it is partial ("I do not claim the leaf"). It claims one closure:

* **EE2t-cover:** the EE2t cell (a = 2, e = 4, |[C,N]| ≥ 8, |[C,H]| ≥ 8, with the §6 inclusions and a paired exit) in which the CD interval [X,H] is a cover, i.e. b_0 = 8, Y_M = H and Y_N = J. The proof is a finite tensor certificate (§2–§3).

It also adds restrictions to the residual cells EE2s and EE2t (§1, §4, §5). I checked every step of the closure and of the restrictions. The closure is fully proved. The restrictions are correct, with one one-line gap that I fill below (§3.4). `leaf_O4_equalEven` stays `sorry`. Its residual cells are now the eight listed in §5.

## 1. Mechanical screen

| script | my run | draft |
|---|---|---|
| `leaf_O4_equalEven_tensor.py` (Python 3, 35 s) | `theta, marked pairs, equal valid triples: 268 248082 0` | same |
| `leaf_O4_equalEven_check.g` (GAP 4.16.1) | `[7249, 276, 3168]`, `[9944, 1652]`, `[1008, 336]`, with no `Error` | same |

**Code audit of `tensor.py`.**
* `ee()` enumerates the equivariant form (2) by first-independence coding. Bit 0 is α and bit 1 is u, and every new basis vector is a fixed vector of R, with u added when its prescribed u-coordinate is 1. This is complete up to t-compatible changes of basis of U: such a change must fix α, preserve R, and send u to u + r. The script imposes det = a_0e_0 + b_0d_0 = 1, independence of α, L_0, S_0, and both slot-rank tests.
* `marked()` covers every rank-two row f_0 of θ^T. Its kernel column plays the role of w + U. The choice of completion for the rows (h_1, h_2) is irrelevant, because the profile uses the whole row space. The choice of completion for the columns (x_1, x_2) is a free choice of x_i mod U.
* `bases()` and `embeddings()` cover every ordered pair (ψ(f_0J), ψ(tJ)) of pencil rows and every basis (φ(u), φ(x_1), φ(x_2)) of C/W with φ(u) the kernel of the f_0 row. They also cover every injective extension of the output identification that is forced on the f_0 row: vectors in the current span outside the image, or one fresh vector. So the u-components of the lifts x_i are not constrained by step 2, as the draft says.
* `profile()` is the stated 15-list invariant over all 7 row combinations and 15 column combinations. It returns `None` when some row image has fewer than 4 elements.

**Independent checks** (my own code, now in `lean/L6/`):
* `leaf_O4_equalEven_review_equivariance.py` brute-forces the t-equivariant θ with U = F_2^2. It finds exactly the 512 tensors of form (2). For U = F_2^4, linear algebra gives an equivariant space of dimension 19, against the 17 of (2). The difference is exactly the (s,x) entry: equivariance alone puts it in R, and form (2) puts it in ⟨α⟩. That extra constraint is the norm identity (t²−1)x = (t+1)(t−1)x ∈ (1+t)U = ⟨α⟩ for t-fixed x mod U, which I verified by hand. So (2) is correct and complete.
* `leaf_O4_equalEven_review_linecheck.py` re-implements the whole line construction with random bases and does not use the draft's normalisations. It samples random θ of form (2) in U = F_2^6, random β = θ^T under random input bases, random f_0, random pencil pairs, random φ: C/R → B/U with kernel ⟨w⟩, and random consistent injective output maps. Over 100,000 samples (seeds 1 and 11–14) it found **8,536** fully valid configurations and **0** with equal line profiles.
* **Non-vacuity control.** With β a random 3×3 tensor instead of θ^T, the same invariant gives equal profiles in 167 of 9,839 valid samples. So the invariant can be equal, and it is the full-cover pairing that excludes equality.

## 2. Audit of the closure (§2–§3)

* **Setting (§2).** a = 2, e = 4 gives I = U, M = HL, D = FL. H/X and J/X are elementary of dimension 3 (L4 §3b, §6). B/U and C/U have dimension 3 because q = 8. [B,J] ≤ U, [C,P] ≤ R and 2C ≤ R hold by L4 §6. Hence θ: (J/X)×(B/U) → U and β: (H/X)×(C/U) → R are well defined and bilinear.
* **Full pairing.** β ≅ θ^T on the output spans, with H/X ↔ B/U = E/C and C/U = E/B ↔ J/X. This was accepted in L4b §7 / L4d. I re-derived it from (A_-,E) ≅ (E,A_+) with A_-X = H and A_+X = J.
* **Slot ranks ≥ 2.** For the H/X slot, the strict fixed index on C applies to h ∉ J. For the C/U slot, a rank-≤1 column gives a plane Q/X with [E : C_E(Q)] ≤ 4, so a member of index 4 above X, which contradicts the cover. A rank-0 column is impossible because C_C(H) = U. Both bounds transfer by the transpose.
* **t-structure.** t² acts trivially on both slots: J/X is abelian and [B,J] ≤ U. On U, t sends u to u+α and fixes R. "t moves both slots" holds: a trivial action on B/U puts the s row in ⟨α⟩, and a trivial action on Λ puts a moved column in ⟨α⟩. I verified the matrix (2) entry by entry. The (m,y) entry is L_0 + c_0α, the u-coordinate of M_0 is c_0 + a_0, and the (s,x) entry is e_0α by the norm identity.
* **Kernel pencil.** (N/J)×(C/W) → R ≅ θ|Λ×(B/U), by any kernel isomorphism. It maps H → J, B → C and U → W, and M/H ≅ L/X.
* **Line tensor.** For each line, (G_v/J)×(C/R) → R is intrinsic:
  * J and C are the CD top and bottom of G_v.
  * R = Ω_1 Z(G_v), because Z(G_v) ≤ C_P(J) = C ≤ N and w is moved by h_v.
  * G_v/J = ⟨t, f_0, h_v⟩ is elementary: t² ∈ J, and the line quotients are abelian (L4 §6).
  * C/R is elementary of dimension 4, with basis u, w, x_1, x_2.

  The entries are as follows: the t row is 0 on w; the f_0 and h rows are 0 on u; the f_0 row is 0 on w (C_C(F) = UW); and h has z_h on w. Every nonzero row of G_v/J has image of size ≥ 4, by the strict fixed index outside J. The 15-list profile is invariant under isomorphisms between lines.
* **Conclusion.** The certificate (checked twice, independently) shows that no full-cover configuration has three isomorphic lines. Hence **EE2t-cover is closed**. Together with L4d (f), this means no EE2 cell has [X,H] a cover.
* **§3 consequences.** These are correct. Every surviving EE2t has a unique plane member Y/X complementary to F/X: two planes would meet in a forbidden line. A J-side plane, if present, covers X and is unique, by equal lengths. Both planes are normal in P. Note that line members may coexist with the J-side plane, but the draft never assumes otherwise.

## 3. Audit of the restrictions (§1, §4, §5)

These change no closure, but they become predicates of the residual cells, so their soundness matters for exhaustiveness.

1. **(1) displacement.** The duals in N's CD lattice give [E:E∩f(E)] = ρ and [E:E∩f(X)] = [E:E∩f^{-1}(X)] = b. The member E(f(E)∩X) is abelian of index ρ/b over E, which gives [X:E] ≥ (ρ/b)². Correct, and GAP-controlled (9,944 pairs).
2. **(3) growth.** Each suffix is defined on its join because every intermediate image has length < n, so it stays in X. The index bound [S_i:S_{i−1}] ≥ [A_+ : A_+∩X] = p holds. Commutation follows for i+j < n. The bound [S_i:E][T_j:E] ≤ [X:E] holds by duality, since the S_i are members. The interior-junction bullet holds: EV∩EV′ ≤ C_{EV}(EV′). At equality, X′ = [EV,EV′] by the standard product-of-abelian-subgroups lemma. The singleton-family bound p_f^{2(k−1)} holds.
3. **§4, EE2s.**
   * **Line isomorphisms preserve N.** N = {g : [C,g] ≤ P_1}, because the w-entry z_h of any g ∉ N lies outside P_1: [C,G_v] = P_1 ⊕ (last-row image), by L4 §8.
   * **s ∉ Y_N/X.** Correct. The kernel line K is t-invariant, and injectivity on (B/U)/K holds by the cover. Strict fixed index gives that the image of l is P_0. The L4 §8 permutation makes t trivial on Λ and on B/U, and then the norm identity applies.
   * **ρ = 8 for every kernel isomorphism.** Correct: M/X is elementary, so t² ∈ f(X). Lines are forbidden via Xf^{-1}(X), and the J-side plane is unique. Also b ∈ {1,4}.
   * **Existence of g with g(E) ≤ X.** Correct, using f([C,Y]) = [B, Y_N], which I re-derived as [f(E), E f(X)] = [B, f(E)].
   * **[X:E] ≥ 64, X′ ⊇ g([C,H]), |P| ≥ 2^24.** These follow. Here [P:X] = 4·4·8.
   * **P_0, P_1 ≤ H′ ∩ J′.** Correct, by descent through ⟨α⟩ = P_1 ∩ J′, which is intrinsic and central.
   * **Moving case, n ≥ 5.** I checked the cases n = 1, 2, 3 and the n = 4 argument: [x,X] = φ_2(Z) = φ_3^{-1}([b,J]) ≤ W∩B = R, against |[b,J]| ≤ 2 for b with [b,J] ≤ R. This gives [X:E] ≥ 64·4^{n−3} ≥ 1024 and |P| ≥ 2^28.
4. **Gap (one line, filled).** The sentence "In particular Z∩P_0 is a line" is not justified in the draft. It follows because f is injective: f(Z∩P_0) = f(Z) ∩ f(P_0) = P_0 ∩ P_1 = ⟨α⟩. Add this sentence.
5. **§5, EE2t with t moving Λ.**
   * **s is in no J-side plane.** Correct: the fixed rows l and s on a t-fixed vector outside K both evaluate into ⟨α⟩.
   * **ρ = 8.** Correct, by the same argument as in §4.
   * **An exit Q = Xf(E) gives [B,Q] = f([f^{-1}(E), E]) ≤ f(U) ∩ U = R.** Correct.
   * **Full case.** Excluded, because the l row vanishes on the ≥ 2-dimensional fixed space.
   * **Plane case.** Excluded, because the moving-row difference vanishes on the fixed columns.
   * **Conclusion.** For every kernel isomorphism, f(E) ≤ X and [X:E] ≥ 64.

**Citations.** The draft cites L4b with the L4d repairs, c4 H2.1, c4 H2.3 (used as a re-run on sections, as L4d required), F13 descent in its preserved-subgroup form, and C_C(F) = UW from L2/L3. All of these are accepted. Nothing on the CONTEXT.md do-not-cite lists is used.

## 4. Minor issues
* §4: add the one-line justification of |Z∩P_0| = 2 given in §3.4.
* §1: "two abelian normal coordinates" in the equality clause is loose. The product-of-abelian-subgroups lemma suffices. The clause is not used in any predicate.
* §6: "Add the universal tests of §1" should list the tests explicitly: (1), (3), and the singleton-family bound.

## 5. Result

**Closed (fully proved):** EE2t-cover, i.e. a = 2, e = 4, |[C,N]| ≥ 8, |[C,H]| ≥ 8, the §6 inclusions, and [X,H] a CD cover (b_0 = 8).

**Open residual cells of `leaf_O4_equalEven` (replacing EE2s and EE2t):**
* EE1r, EE2l, EE3s, EE3l: unchanged from L4d, plus the §1 tests.
* **EE2s-fix:** EE2s with t trivial on P_0, plus:
  * [X:E] ≥ 64;
  * some kernel map with g(E) ≤ X;
  * P_0, P_1 ≤ H′ ∩ J′;
  * s ∉ Y_N/X;
  * |P| ≥ 2^24.
* **EE2s-move:** EE2s with t moving P_0. The same predicates hold, plus shortest exit n ≥ 5, [X:E] ≥ 1024 and |P| ≥ 2^28.
* **EE2t-fixΛ:** EE2t with t trivial on Λ, plus a unique intermediate plane member Y/X ⊕ F/X = H/X.
* **EE2t-moveΛ:** EE2t with t moving Λ, plus:
  * a unique intermediate member on the H side;
  * every kernel isomorphism has f(E) ≤ X, so there is no one-step kernel exit;
  * [X:E] ≥ 64;
  * no J-side plane member contains s.

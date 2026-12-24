# leaf_O4_equalMixed — L6 draft (uniform-proof direction)

**Status: NOT CLOSED.** The three L5 residual cells (EM-ext-res, EM-ker-conf, EM-ker-mov; L/X noncyclic,
a ≥ 4, paired index p ∈ [4,2a]) remain open. This round adds rigorous structural lemmas (L1–L4, C′)
and an exhaustive refinement of each residual cell into a FULL (e = a) and a PARTIAL (e > a) sub-cell.
The FULL sub-cells are reduced to an explicit isomorphism-type compatibility condition; nothing below
closes a cell outright.

Notation as in L5 draft: H = H_M, J = H_N (CD tops), B = Z(H) = K_M, C = Z(J) = K_N, F = H∩D,
L = J∩D, X = H∩J (top of CD(D)), E = BC = Z(X), I = B∩C, [H:X] = [J:X] = [B:I] = [C:I] = 4a,
[F:X] = [L:X] = a ≥ 4, e = [M:H] = [N:J], U = Z(M) ≤ B, W = Z(N) ≤ C, R = Z(P) = Z(G_v) = U∩W,
equal weight m(P) = m(D) = m(M) = m(N) = m(G_v). P = G (the ambient group of the leaf).

## 1. New lemmas (proved)

Standard CD facts used (Cossey–Hawkes–Mann lattice facts, all elementary): CD(G) is a modular
sublattice closed under ∩ and join; for A ∈ CD(G), C_G(A) ∈ CD(G) and C_G(C_G(A)) = A;
m(A) = |A||C_G(A)| = m(G).

**L1 (index bookkeeping).** j = 4 and [H:F] = 4 give N = DJ, M = DH, M/H ≅ D/F, N/J ≅ D/L, both of
order e; [D:FL] = e/a; |D| = |X|·a·e, |P| = 16·a·e·|X|.
*Proof.* [N:D] = 4 = [J:L] = [J:J∩D], so |DJ| = |D||J|/|L| = |N|. Same for M. Second iso theorem. ∎

**L2 (double centraliser / faithful action).** H ∈ CD(P), C_P(H) = B, C_P(B) = H. Hence P/H acts
faithfully on B, and for H ≤ Y ≤ P: |Y|·|C_P(Y)| ≤ m(P) = |H||B| and C_P(Y) = C_B(Y)
(as C_P(Y) ≤ C_P(H) = B), so [Y:H] ≤ [B:C_B(Y)], with equality iff
Y ∈ CD(P). For H < Y ≤ M the inequality is strict (H is the CD top of M and m(M) = m(P)).
Also C_D(B) = F, so D/F acts faithfully on B and every nontrivial Q ≤ D/F satisfies
[B:C_B(Q)] ≥ 2|Q| (strict inequality, Y = HQ ≤ M). Symmetric for J, C, L.
*Proof.* m(H) = m(M) = m(P) puts H in CD(P); C_P(H) ⊇ Z(H) = B, and |C_P(H)| ≤ m(P)/|H| = |B|.
so C_P(H) = B ∈ CD(P), and C_P(B) = C_P(C_P(H)) = H by CD duality. C_D(B) = D∩H = F. ∎

**L3 (kernel module isomorphism).** A kernel isomorphism f: M → N (kernel cells) restricts to
β = f|_B : B → C with θ: D/F ≅ D/L induced, β(b^d) = β(b)^{θ(d)}, β(U) = W.
*Proof.* f maps the characteristic H to J, Z(H) to Z(J), Z(M) to Z(N); D/F ≅ M/H by L1. ∎

**L4 (the join HJ).** HJ ∈ CD(P), C_P(HJ) = I, C_P(I) = HJ, and HJ centralises I.
P = D·HJ, D∩HJ = FL, P/HJ ≅ D/FL (order e/a) acts faithfully on I with
[Y:HJ] ≤ [I:C_I(Y)] for HJ ≤ Y ≤ P; C_I(P) = R. Consequently a ≤ e ≤ a·[I:R], and
e = a ⇔ I = R ⇔ P = HJ ⇔ P ∈ CD(P).
*Proof.* CD(P) is closed under joins; C_P(HJ) = C_P(H)∩C_P(J) = B∩C = I. Since |P| = 16ae|X| and
|HJ| = |H||J|/|X| = 16a²|X|, [P:HJ] = e/a. Faithfulness and the bound: as in L2 with (HJ, I). ∎

**C′ (refined Lemma C).** For any property φ(x, J) invariant under isomorphisms of the pair
(J, conjugation by x) — e.g. x involution, x² ∈ C, |C_J(x)|, |[C,x]|, order of xJ — the set
S_φ = {x ∈ P : φ} satisfies |S_φ ∩ (G_v ∖ N)| = (|S_φ| − |S_φ ∩ N|)/3 for each of the three lines v.
Kernel version: #{x ∈ M : φ(x,H)} = #{x ∈ N : φ(x,J)}.
(Properties involving C_{G_v}(x) are NOT admissible: they depend on v.)

Also recorded: exterior involutions lie only in D m_v ∪ D t² m_v; d_v + n_v = c; Σ_v d_v = d_0;
μ = 1 forces B, C elementary (otherwise descent through B² = C² = I² — T1).

## 2. Exhaustive refinement of the residual cells

By L4, every residual cell splits as

* **FULL (e = a):** P/X = H/X × J/X, D = FL, I = R, M = HL, N = FJ, G_v = H_v J with H_v = H∩G_v,
  G_v/J ≅ H_v/X. Forced compatibilities: the three index-2 subgroups H_v/X ⊇ F/X of H/X are pairwise
  isomorphic compatibly with their action on C (C_C(H_v) = R); L/X ≅ F/X; the modules (L/X on B) and
  (F/X on C) are isomorphic with U ↔ W.
* **PARTIAL (e > a):** D/FL ≠ 1 acts faithfully on I, I ⊋ R, [I:R] ≥ e/a ≥ 2, every d ∈ D∖FL moves I.

Remaining cells (exhaustive, 6):

| cell | sub-cell | status |
|---|---|---|
| EM-ext-res | FULL e=a | OPEN (reduced to compatibility above) |
| EM-ext-res | PARTIAL e>a | OPEN |
| EM-ker-conf | FULL e=a | OPEN (reduced; L3 gives β: B→C module iso) |
| EM-ker-conf | PARTIAL e>a | OPEN |
| EM-ker-mov | FULL e=a | OPEN (reduced) |
| EM-ker-mov | PARTIAL e>a | OPEN |

Ideas tried and not completed: lattice-theoretic identification of X inside CD(M), CD(N) (would give
T-descent as in the closed c = 0 cell); invariants Z∩Φ, [B,D] vs [C,D] — no obvious asymmetry
survives the kernel isomorphism.

## 3. GAP screen

`leaf_O4_equalMixed_cd.g` (output `leaf_O4_equalMixed_cd.out`) screens L2 and L4 on all nonabelian
groups of order 32 and every 3rd group of order 64: (S1) for normal M with m(M) = m(G): H_M ∈ CD(G),
C_G(Z(H_M)) = H_M, and [Y:H_M] ≤ [B:C_B(Y)] with equality iff Y ∈ CD(G); (S2) for normal
self-centralising members H, J: C_G(HJ) = Z(H)∩Z(J), HJ centralises it, [G:HJ] ≤ [I:I∩Z(G)].
A first version failed only because the member filter omitted C(A) ≤ A (fixed). See the .out file
for the final count line (the run was still in progress when this draft was written, with no assertion
failure so far); the lemmas are standard CD-lattice consequences independent of the screen.

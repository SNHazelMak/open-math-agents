# L4, `leaf_O4_strictEven_partialOne`: normal form of the singleton-top, partial-product branch

**Status: NOT CLOSED.** This draft proves a structural normal form for the leaf and splits it into
two exhaustive Lean-encodable sub-branches, `aOne` (a = 1) and `aLarge` (a ≥ 2). It closes
**neither**. What is proved below is a set of lemmas that hold on the whole leaf, plus the
sub-branch-specific facts of §4 and §5. The residual statements are in §6. One generic lemma was
screened in GAP (§7).

The leaf hypotheses are `Skeleton.lean` `leaf_O4_strictEven_partialOne`. They include the minimum
witness, b = 1, plane (MN = P), s = 1, `O4.strictEven` (j = 2, e ≥ 8, m(P) = 4m(D)), 2a < e
(n > 1), k = 1 and `singletonTops` (H = B, J = C, X = I, from L3 §4). I use the O4 notation of
`CASETREE.md`: F = H∩D, L = J∩D, T = B∩D, C₀ = C∩D, T₀ = B∩J, and U, W, R as in `L2/leaf_O4_draft.md`.
P/D ≅ C4×C2², M/D ≅ C2², N/D ≅ C4 and [P:M] = [P:N] = 4. G_v ⊇ N, with [G_v:N] = 2, for the three
lines v of V = M/D. K = MΦ(P) = BCD has index 2 in P. Only the following are cited: L2
“Setup”/(1)/“Strict weight: basic consequences” (accepted, `L2/leaf_O4_review.md`), and L3 §§3–4
(accepted, `L3/leaf_O4_strictEven_review.md`). L3 §9 is **not** used.

## 1. Orders and intersections

Because H = B and J = C, F = T, L = C₀ and X = I. From L2 (1) and the strict basics:

$$[B:T]=4,\ [T:I]=a,\ [B:I]=[C:I]=4a,\ [C:C_0]=2,\ [C_0:I]=2a,\ [M:B]=[D:T]=e,\ n=[D:TC_0]=e/(2a).$$

Thus |D| = e|B|/4, |M| = |N| = e|B|, |P| = 4e|B|, |K| = 2e|B| and |G_v| = 2e|B|.

**Lemma 1.1.** C∩M = C₀, B∩N = T, CM = K, BN = P, D∩BC = TC₀ and BCD = K.

*Proof.* CD/D is the order-2 subgroup of N/D ≅ C4. This lies in K/D, so C ≤ K. Also C ⊄ M, since
otherwise C ≤ D, contradicting [C:C₀] = 2. Hence CM = K, because [K:M] = 2. Then
|C∩M| = |C||M|/|K| = |B|/2 = |C₀|, and C₀ ≤ C∩M. Next, BN ⊇ BD = M and BN ⊇ N, so BN = MN = P. Hence
|B∩N| = |B||N|/|P| = |B|/4 = |T|. BCD = MC = K. Since T∩C₀ = B∩C∩D = I (as I ≤ T ≤ D),
|TC₀| = a|B|/2, and |D∩BC| = |D||BC|/|K| = (e|B|/4)(4a|B|)/(2e|B|) = a|B|/2. ∎

By Dedekind (B ≤ M, C ≤ N ≤ G_v):

$$M\cap BC=BC_0,\quad N\cap BC=CT,\quad G_v\cap BC=CB_v\quad(B_v=B\cap G_v,\ [B_v:T]=2,\ [B_v:I]=2a).$$

The indices are [M:BC₀] = n, and [N:CT] = [G_v:CB_v] = [P:BC] = 2n.

## 2. The faithful action on I (all a)

**Lemma 2.1.** C_P(B) = B, C_P(C) = C, C_P(I) = BC and C_P(BC) = I. BC has Z(BC) = I and
[B,C] ≤ I. The commutator pairing B/I × C/I → I is biadditive, with C_B(C) = C_C(B) = I.

*Proof.* The first two are L2 “Setup” (C_P(B) = H, C_P(C) = J) with H = B and J = C. The optimal
pair (HJ, X) = (BC, I) of L2 (1) gives the next two. If bc ∈ Z(BC), then c centralizes B, so c ∈ I,
and then b ∈ C_B(C) = B∩C = I. [B,C] ≤ B∩C because both are normal. Biadditivity holds because
[B,C] ≤ I is centralized by BC. ∎

**Corollary 2.2.** Q := P/BC, of order 2n, acts faithfully on I. Its index-2 subgroup is
Q₀ = K/BC ≅ D/TC₀ (order n). C_D(I) = TC₀, so **n > 1 holds exactly when D acts nontrivially on
I**. M acts on I through Q₀. N and every G_v act through all of Q, because
N/CT ≅ G_v/CB_v ≅ P/BC (NBC = G_vBC = P).

**Lemma 2.3 (strict fixed-index bound).** Let Y ∈ {M, N, G_v} with unique CD member A_Y
(B, C, C respectively). For every A_Y < Y' ≤ Y, [A_Y : C_{A_Y}(Y')] > [Y':A_Y].

*Proof.* The commuting pair (Y', C_{A}(Y')) has weight |A|²[Y':A]/[A:C_A(Y')]. This is at most
m(Y) = |A|². Equality would make Y' ≠ A a CD member of Y, against the singleton CD lattice
(H_Y = K_Y = A_Y: L2 Setup for G_v, `singletonTops` for M and N). ∎

**Corollary 2.4.** C_B(C₀) = I and C_C(B_v) = I. For a ≥ 2, C_C(T) = IW. Consequently:

* Z(C_M(I)) = Z(BC₀) = I.
* Z(C_{G_v}(I)) = Z(CB_v) = I.
* Z(C_N(I)) = Z(CT) = IW (a ≥ 2), while for a = 1, C_N(I) = C.

*Proof.* Apply 2.3 to Y' = BC₀ (index 2a), Y' = CB_v (index 2a) and Y' = CT (index a, only when
a ≥ 2). The centralizers contain I, which has index 4a in B and in C. W ≤ C_C(T) because W is
central in N, and W ⊄ I because w acts on B with kernel T (L2 strict basics). The centre
computations repeat the proof of 2.1. ∎

**Corollary 2.5 (half-weight closed pairs).** Each of M, N and G_v has a closed commuting pair of
weight exactly m/2 (m = |B|²) whose top contains its CD member:

* (BC₀, I) in M;
* (CT, IW) in N (a ≥ 2);
* (CB_v, I) in G_v.

In particular, each of these pairs witnesses equality in 2.3 up to the factor 2:
[A:C_A(Y')] = 2[Y':A].

Remarks. (i) In M and in G_v, I is a fixed point of S ↦ Z(C_Y(S)), but in N (a ≥ 2) the same map
sends I to IW. This is the asymmetry a descent would need to exploit. I did **not** find an
intrinsic rule giving the same subgroup in M and N. (ii) L3 §3 (accepted at every n) still gives
E·T ≠ B for E = {b ∈ B : [b,M] ≤ U} = Z₂(M)∩B.

## 3. Exhaustive split

Since a = [T:I] is a power of two, the leaf splits into:

* **`aOne`:** a = 1. Then e = 2n ≥ 8, T = I, C₀ = IW, n = e/2 ≥ 4.
* **`aLarge`:** a ≥ 2. Then e = 2an ≥ 8.

Lean encoding: the row's `a` is the index [F:X] already present in the O4 data. The split is
`a = 1 ∨ 2 ≤ a`, and both branches keep every leaf hypothesis.

## 4. Sub-branch `aOne` (a = 1): proved facts

**Lemma 4.1.** T = I, C₀ = IW, and B/I ≅ C2² ≅ Z. Moreover

$$M/I=B/I\times D/I .$$

So B/I is a direct factor of M/I, and B∩Φ(M) ≤ I.

*Proof.* [T:I] = 1. W ≤ Z(N)∩D ≤ C∩D = C₀ and W ⊄ I, while [C₀:I] = 2. The map b ↦ [b,w] is a
homomorphism B → R with kernel C_B(w) = T and image Z (order 4, elementary), so B/T ≅ Z. B and D
are normal in M, with B∩D = T = I and [B,D] ≤ T = I (L2 strict basics). Hence B/I and D/I commute
modulo I, meet trivially, and generate M/I. Since Φ(M/I) = Φ(D/I) ≤ D/I, it follows that
(B∩Φ(M))I/I ≤ B/I ∩ D/I = 1. ∎

**Lemma 4.2.** C_N(I) = C, so N/C (order e) acts faithfully on I. C_M(I) = BW, and D/IW (order n)
acts faithfully on I. Hence w acts trivially on I but nontrivially on B.

*Proof.* These are §1 and Cor. 2.2 with T = I and C₀ = IW. ∎

**Lemma 4.3 (transported layer differs).** Fix a kernel isomorphism f : M → N, so f(B) = C. Put
I* = f(I) and I' = f⁻¹(I). Then:

* I* ⊴ N with [C:I*] = 4 and [C,N] ≤ I*.
* The kernel of N on I* is f(BW) ⊋ C.
* **I* ≠ I and I' ≠ I.**
* W ≤ I*.

*Proof.* Apply f to 4.1 and 4.2. The elements of N/C acting trivially on I* are f(BW)/C, of order 2.
By 4.2, N/C acts faithfully on I, so I* ≠ I. Symmetrically, w acts trivially on I but nontrivially
on I', since f(w) ∉ C acts nontrivially on I by faithfulness. Finally, [C,N] = f([B,M]) ≤ f(I) = I*.
W is central in N, so f⁻¹(W) = U ≤ Z(M) ≤ C_B(D) ≤ I. ∎

**Lemma 4.4.** Z(M) = C_I(D) ≤ I, [I : Z(M)] ≥ n, and C_I(N) = Z(N)∩I = Z(P)∩I.

*Proof.* Z(M) ≤ C_M(B) = B, and an element of B is central in M = BD iff it centralizes D. Hence
Z(M) = C_B(D). Also C_B(D) ≤ I, because [b,w] ≠ 1 for b ∈ B∖I. Lemma 2.3 with Y' = M gives
[B:C_B(D)] > e, that is 4[I:Z(M)] > 2n. Since the indices are powers of two, [I:Z(M)] ≥ n. For the
last identity: an element of I∩Z(N) centralizes B (I ≤ B, abelian) and D ≤ N, hence M = BD, hence
P = MN. ∎

## 5. Sub-branch `aLarge` (a ≥ 2): proved facts

By L3 (3) (accepted), Z(M) = U, Z(N) = W, Z(P) = R. Additionally:

**Lemma 5.1.** Z(M) = U = C_I(D), and C_I(N) = R. In particular D acts on I with fixed points
exactly U, and N with fixed points exactly R.

*Proof.* Z(M) = C_B(D) as in 4.4. Since C₀ ≤ D and C_B(C₀) = I (Cor. 2.4), C_B(D) ≤ I. This gives
U = C_I(D). Next, C_I(N) = I∩Z(N) = I∩W. This is R because
W ⊄ I and [W:R] = 2. ∎

**Special case n = 2** (e = 4a; Lean: `e = 4*a`). Then Q₀ = ⟨dBC⟩ has order 2, and
M = BC₀⟨d⟩ with d² ∈ TC₀. d induces an involutory automorphism of I with C_I(d) = U, so
[I:U] = |[I,d]|. No contradiction was reached.

## 6. Residuals (Lean-encodable)

All of the following remain **OPEN**. They inherit every leaf hypothesis, plus:

| residual | extra hypothesis | proved extra structure (§§1–5) |
|---|---|---|
| `partialOne_aOne` | a = 1 (so e = 2n ≥ 8) | T = I, C₀ = IW, M/I = B/I × D/I, N/C faithful on I, f(I) ≠ I |
| `partialOne_aLarge` | 2 ≤ a | Z(M)=U=C_I(D), C_I(N)=R, Z(C_N(I)) = IW vs Z(C_M(I)) = Z(C_{G_v}(I)) = I |

If one more level is wanted, `aLarge` splits further into `n = 2` (e = 4a) and `n ≥ 4` (e ≥ 8a).
This adds no closure.

Suggested next attacks:

* **`aOne`:** compare the two index-4 N-invariant subgroups I and I* = f(I) of C. N/C is faithful on
  the first and has a kernel of order 2 on the second; [C,N] ≤ I*∩IW. A counting statistic
  x ↦ [C:C_C(x)] over G_v∖N (C is intrinsic in G_v, so the counting identity applies) may separate
  the lines.
* **`aLarge`:** look for an intrinsic rule equal on M and N. Z(C_Y(·)) fails at I as shown in 2.4, but
  [A_Y, Y] or the half-weight pairs of 2.5 are candidates.

## 7. GAP screening

`partialOne_screen.g` (deleted after the run) checked Lemma 2.1's generic content over all non-abelian
groups of order 64. For every ordered pair B ≠ C of equal-order abelian normal self-centralizing
subgroups, it tested Z(BC) = B∩C = C_P(BC) and [B,C] ≤ B∩C: **4722 pairs, 0 failures**. The other
lemmas are index/Dedekind computations or direct applications of Lemma 2.3. They depend on the
witness hypotheses (singleton CD lattices), which cannot be realized in small groups, so they were
not screened.

## 8. Transfer to sibling leaves

* **partialLarge (n > 1, k ≥ 2).** Here H ≠ B in general. The following do **not** transfer, because
  they use H = B and J = C (C_P(B) = B, C_P(I) = BC, Z(BC) = I):
  * Lemmas 2.1, 2.4 and 4.x.
  * Lemma 2.3 transfers only in the singleton-lattice form for G_v, where H_{G_v} = K_{G_v} = C still
    holds by L2 Setup.
  * Cor. 2.2 survives only in the weaker form [D : C_D(X)] relations.
* **fullLarge (n = 1).** Cor. 2.2 degenerates: D centralizes I, which is exactly how L3 closed
  fullOne. Lemmas 2.1–2.5 hold verbatim when k = 1, but fullLarge has k ≥ 4, so they do not apply.

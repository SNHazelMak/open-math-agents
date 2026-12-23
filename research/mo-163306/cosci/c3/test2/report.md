# c3/test2 — H6: the characteristic involution-annihilator hyperplane

Notation (Case 2, which is forced by Theorem 4): D = M ∩ N, P/D ≅ C4 × C2², K = MΦ(P) (unique maximal containing M),
L = N ∩ K (index 2 in N), G_v (v = 1,2,3) the overgroups of N, E_v = G_v ∩ K, H_v = M ∩ G_v.
χ: P → P/M ≅ C4 → C2 the "parity" character, ker χ = K. Pick t ∈ N ∖ L (t generates N/D ≅ C4 and P/M).
T(X) = ⟨x ∈ X : x² = 1⟩, U(X) = T(X)Φ(X), A(X) = Hom(X/T(X), C2) ≅ dual of X/U(X), a(X) = dim A(X).

Status tags: PROVED / COMPUTED / CONJECTURED / DEAD_END / WITNESS.

## 1. Basic lemmas (PROVED)

**L0 (exterior involutions, minimum witness).** Let e_v = #involutions in G_v ∖ N. In any witness e_1 = e_2 = e_3,
and in a minimum witness e_v > 0.
*Proof.* The counting identity c(G_1)+c(G_2)+c(G_3) = c(P) + 2c(N) for c = involution count gives
e_1+e_2+e_3 = c(P) − c(N); since G_v are isomorphic, c(G_v) are equal, so the e_v are equal. If e_v = 0 then every
involution of P lies in N, hence c(N) = c(P); as M ≅ N, c(M) = c(N) = c(P), so every involution lies in M ∩ N = D.
Then T(P) = T(M) = T(N) = T(G_v) =: T ≠ 1 is the same subgroup, cut out by the isomorphism-invariant functor T in
M, N and every G_v, so P/T is a witness of smaller order (Lemma 10 descent: M/T ≅ N/T, G_v/T pairwise isomorphic,
P/M, P/N unchanged). ∎

**L1 (χ annihilates involutions).** χ ∈ A(P) and χ|_X ∈ A(X) for X ∈ {N, G_v}, nonzero on each; χ|_M = 0.
*Proof.* Lemma A: all involutions of P lie in K = ker χ. N ⊄ K, G_v ⊄ K. ∎

**L2 (injectivity).** If e_v > 0 then restriction A(G_v) → A(N) is injective; hence a(G_v) ≤ a(N).
*Proof.* The kernel consists of characters of G_v/N ≅ C2 killing T(G_v); the nontrivial one has kernel N and is
nonzero on an involution of G_v ∖ N. ∎

**L3 (guard ⇒ intrinsic hyperplanes).** Assume a minimum witness with a(N) = 1. Then L = U(N) is the unique
maximal subgroup of N containing T(N); E_v = U(G_v) is the unique maximal subgroup of G_v containing T(G_v); and
H := U(M) is the unique maximal subgroup of M containing T(M). Moreover H ≅ L (any isomorphism M → N carries U(M)
to U(N)), E_1 ≅ E_2 ≅ E_3, and H, L, E_v are normal in P.
*Proof.* a(N) = 1 and χ|_N ≠ 0 give A(N) = ⟨χ|_N⟩, whose kernel is L. By L0+L2, a(G_v) ≤ 1 and χ|_{G_v} ≠ 0, so
A(G_v) = ⟨χ|_{G_v}⟩ with kernel G_v ∩ K = E_v. a(M) = a(N) = 1 by M ≅ N. U(·) is characteristic, and M, N, G_v ⊴ P. ∎

**L4 (structure of (K, L)).** K = ML, K/L ≅ C2², and the three subgroups strictly between L and K are exactly E_1,
E_2, E_3. *Proof.* In P/D = C4 × C2², K/D = 2C4 × C2², L/D = 2C4 × 0, E_v/D = 2C4 × ℓ_v. ∎

**L5 (the single bit).** Let H ⊴ P be any maximal subgroup of M normal in K. Then K/H is abelian of order 4,
M/H ≅ C2, and K/H ≅ C4 ⇔ t⁴ ∉ H (the class of t⁴ mod H does not depend on the choice of t ∈ P ∖ K).
*Proof.* K = M⟨t²⟩, |K/H| = 4. Every element of K ∖ M is t²m, and in the abelian group K/H, (t²m)² ≡ t⁴m² ≡ t⁴
since m² ∈ Φ(M) ≤ H. Cyclic iff an element outside M/H has order 4. For t' ∉ K, t'² ∈ K ∖ M. ∎

**Theorem 1 (descent bit).** In a minimum witness with a(N) = 1: t⁴ ∈ H = U(M), i.e. K/U(M) ≅ C2².
*Proof.* Otherwise (K, H, L) is a witness of order |P|/2: H ≅ L (L3), K/H ≅ C4 (L5), K/L ≅ C2² and the three
intermediate groups are the pairwise isomorphic E_v (L3, L4); H, L ⊴ K. ∎

**Theorem 2 (parity of the family S).** In a minimum witness with a(N) = 1 — in fact, in any minimum witness in
which E_1 ≅ E_2 ≅ E_3 — let S = {J maximal in M : J ≅ L, t⁴ ∉ J}. Then no J ∈ S is normalized by t², and |S| is even.
*Proof.* Conjugation by t² preserves M, the isomorphism type, and t⁴; t⁴ ∈ M fixes every maximal subgroup of M.
So ⟨t²⟩ acts on S through an involution. A fixed J is normal in K = M⟨t²⟩, and (K, J, L) is a smaller witness by
L5 and L4. So all orbits have length 2. ∎
Note: Theorem 2 needs only E_1 ≅ E_2 ≅ E_3; the guard a(N) = 1 is one sufficient condition (L3) for this.

## 2. The decisive negative result: the H6 descent bit is always vacuous (PROVED)

For a coset X of D write i(X) = number of involutions in X. K/D = ⟨t²D⟩ × M/D ≅ C2³ has cosets D, t²D, m_vD,
t²m_vD (v = 1,2,3; m_vD the nontrivial coset of D in H_v = M ∩ G_v). Cosets tD, t³D and all of P ∖ K have no
involutions (Lemma A).

**L6 (involution balance).** In every Case-2 marking with c(M) = c(N) (in particular whenever M ≅ N):
i(t²D) = i(m_1D) + i(m_2D) + i(m_3D).
*Proof.* M = D ⊔ m_1D ⊔ m_2D ⊔ m_3D and N = D ⊔ tD ⊔ t²D ⊔ t³D. Subtract c(D) from c(M) = c(N). ∎

**L7 (K ∖ M always contains an involution).** In a Case-2 marking with c(M) = c(N), if K ∖ D contains an involution
then so does K ∖ M = t²D ∪ t²m_1D ∪ t²m_2D ∪ t²m_3D. In a minimum witness this hypothesis holds (L0).
*Proof.* If the involution lies in some m_vD then i(t²D) > 0 by L6. Otherwise it already lies in K ∖ M. ∎

**Corollary 8 (vacuity).** In a minimum witness, for EVERY J ≤ M with J ⊴ K and |M : J| = 2, K/J ≅ C2²; in
particular t⁴ ∈ J. So Theorem 1 (t⁴ ∈ U(M)) and Theorem 2 (no t²-fixed member of S) hold automatically for
every group with an involution in K ∖ D, and yield NO restriction on a minimum witness.
*Proof.* Take an involution s = t²m ∈ K ∖ M (L7). In the abelian group K/J of order 4, s² = 1 lies in J, so K/J has
exponent 2. (Equivalently: every J ∈ S, i.e. with t⁴ ∉ J, fails to be t²-invariant for trivial reasons.) Note that
any J ≤ M with K/J cyclic is automatically maximal in M, so this rules out every C4-kernel of K inside M. ∎

**L9 (involutions generate K modulo D).** In a minimum witness T(P)D = K, and either
 (A) i(t²D) > 0: then T(N)D = L, T(G_v)D = E_v for all v; or
 (B) i(t²D) = 0: then i(m_vD) = 0 for all v, all exterior involutions lie in the cosets t²m_vD, and
     T(M) = T(N) = T(D).
*Proof.* Each v contributes an involution in m_vD or t²m_vD (L0). In (A), t² lies in the span of involution cosets,
and so do m_v or t²m_v for each v, which span K/D ≅ C2³. In (B), L6 gives i(m_vD) = 0, so the involutions sit in
t²m_1D, t²m_2D, t²m_3D, whose images span ⟨t²m_1, t²m_2, t⁶m_1m_2m_3 = t²⟩ = K/D. The remaining statements are
read off from the coset decomposition (in (B) the involutions of M and N all lie in D). ∎

**Theorem 2′ (the only non-vacuous form of the descent).** In a minimum witness with E_1 ≅ E_2 ≅ E_3 (e.g. when
a(N) = 1), no normal subgroup J of K with K/J ≅ C4 is isomorphic to L. *Proof.* (K, J, L) would be a smaller
witness (L4). By Corollary 8 such a J is never inside M; its index-2 overgroup J⁺ contains T(K) = T(P) and therefore
satisfies J⁺D = K by L9. ∎
This is a genuine constraint, but it is not a contradiction. It is a "no smaller witness inside K" statement
and gives no global obstruction.

## 3. Computations (COMPUTED)

Scripts: h6lib.g (functions H6T, H6U, H6a, H6Marking, H6Scan), h6drv.g (summary), run32.g / run64.g / run128.g
(output of 128 in run128.out), nm.g + nm1..4.g (near-misses, output nm.out), q.g + q1.g (Theorem 2′ on Q256).
Every Case-2 marking (P, M, N) with M ≅ N (IdGroup) at orders 32, 64, 128 (all SmallGroups with d(P) ≥ 3 and a C4
quotient): 80 + 568 + 5,996 = 6,644 markings.

- L6 (involution balance) holds in all 6,644 markings.
- K ∖ M contains an involution in all 6,644 markings; consequently K/U(M) ≅ C2² and t⁴ ∈ U(M) whenever a(N) = 1
  (80 + 568 + 3,608 markings with a(N) = 1), and the family S of Theorem 2 is EMPTY in every one of them
  (S = 0, fixed = 0). This confirms Corollary 8: the descent bit never fires.
- Local implications (no equality of overgroups assumed) all verified with 0 failures: when a(N) = 1, U(M) has
  index 2 and U(M) ≅ L; E_v = U(G_v) for every v with e_v > 0; L5 consistency; K/L ≅ C2²; for pairs with
  e_v, e_w > 0, G_v ≅ G_w ⇒ E_v ≅ E_w.
- a(N) distribution: order 32/64 always 1; order 128: a(N) = 1 in 3,608, a(N) = 2 in 2,388 (always a(M) = a(N)).
- No marking of order ≤ 128 has e_v > 0 for all three v (e_v > 0 for exactly one v, except 16 markings with two);
  T(P)D = K holds exactly in those 16 markings. This matches L0 + L9.
- Near-misses (order 4096/2048, M ≇ N, the evaluator's invariant-matched markings):
  r9_yes/cand_Q256.g and r8_yes/cand_256_53064.g: a(N) = a(M) = a(G_v) = 1 (guard holds), e = [64,64,64],
  i(t²D) = 96 = 3·32 = Σ i(m_vD) (case A of L9), T(P)D = K, involution in K ∖ M. r8_yes/cand_128_1621.g:
  guard holds, e = [32,32,32], case A. cosci/c1/test1/cand_stem.g: e = [0,128,0] (L0 violated, consistent with
  its G-match 0.67). So the guard is COMMON among the G-matched near-misses, and they satisfy every H6
  constraint. H6 cannot explain why they fail.
- Theorem 2′ on Q256: K has no C4 quotient at all (K^ab ≅ C2^6), the three E_v share invariants
  (C2^6, |Z| = 4, |E'| = 16, 41 involution classes); nothing to descend to.

## 4. Status of the strategy

DEAD_END. The H6 descent "t⁴ ∉ U(M) ⇒ (K, U(M), L) is a smaller witness", and its family version (an odd family S or
a t²-fixed member), is correct but vacuous. By L6/L7, in every Case-2 marking with c(M) = c(N) and an involution in
K ∖ D (in particular in every minimum witness), K ∖ M contains an involution, so K/J ≅ C2² for every K-normal
maximal subgroup J of M. Iterating the annihilator construction in the even subgroups only yields configurations
(K; U(M), L) with two C2² quotients, H ≅ L and isomorphic E_v. That is the trivial "C2²/C2²" analogue of the
problem, which has solutions (e.g. H = L), so there is no contradiction to iterate on.

Surviving by-products (PROVED, new and citable for a minimum witness): L0 (equal and positive exterior involution
counts), L6 (involution balance), L9 (T(P)D = K, cases A/B), Theorem 2′ (K has no C4-kernel isomorphic to L when
the E_v are isomorphic, e.g. under a(N) = 1).

OPEN / CONJECTURED. Case B of L9 (no involutions in t²D, all exterior involutions in t²m_vD, T(M) = T(N) = T(D))
looks fragile: T(D) is a common subgroup of M and N, but there is no evident functor recovering it inside G_v, so
Lemma 10 descent does not apply directly. All observed G-matched near-misses are case A. Conjecture: a minimum
witness is in case A.

No candidate group was produced. The strategy is a disproof strategy, and its YES-side content (the guard and the
case A constraints) is already satisfied by the existing 87.14 leaders.

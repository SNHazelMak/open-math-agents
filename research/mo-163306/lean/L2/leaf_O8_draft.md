# leaf_O8 — draft (L2, uniform-proof direction)

**Verdict: NOT proved.** O8 is reduced to a rigid normal form (Lemmas 1–6, all proved below). The normal form
splits exhaustively into two sub-branches, **O8a** and **O8b**, and both stay OPEN. No step uses a do-not-cite
item.

## 0. Hypotheses and faithfulness

The Lean leaf `leaf_O8` assumes: `Branch 1 1` (a minimum witness, non-escaping, r = d = 1, H_M ≰ D), `b = 2`,
`Common`, `2 ≤ s`, `q = 4` and `HN ⊔ D = N`. The informal CASETREE O8 has the same hypotheses, and HN ⊔ D = H_N D
because D ⊴ P. So the Lean leaf is the informal branch.

There is one caveat (review_L1 issue 1): `b` is a maximum over the lines. Its uniformity, b = 2 on every line, comes
from c3 H5.5/H5.7 and has to be re-derived inside the Lean proof.

The arguments below never use `Common` or `q = 4`. Both follow from Lemma 1 anyway: K_{G_v} = Z(G_v) = R for every v,
and q = [M : D] = 4.

Notation is as in CASETREE §1: S = Ω₁Z(D), U, W, R, V = M/D, t, and m_v ∈ H_v∖D. "Normalised weight" means
w_X(Y)/(|D||R|).

## 1. Lemma 1 (centres are elementary; all six groups are CD-top)

**Statement.** In O8:
- H_X = X and K_X = Z(X) for X ∈ {D, M, N, G_1, G_2, G_3}.
- Z(D) = S, Z(M) = U, Z(N) = W, Z(G_v) = Z(P) = R, and these are all elementary abelian.
- dim S/R = 3, dim U/R = dim W/R = 1, U ∩ W = R, and UW is a hyperplane of S.
- m(X) = |D||S| for X ∈ {D, M, N, G_v}.

**Proof.**
1. **CD tops.** c4/test1 H2.9 (CLOSED-VERIFIED, referee accepted; its hypotheses are a minimum non-escaping witness,
   d = 1, s ≥ 2, H_N D = N and b = 2) gives H_X = X. It also gives K_D = K_M S = K_N S and s = 2. Since
   K_X = C_X(H_X), we get K_X = Z(X).
2. **Squares of the centres agree.** Z(D) = Z(M)S = Z(N)S with S elementary inside the abelian group Z(D), so
   Z(D)² = Z(M)² = Z(N)².
   - For the overgroups: Z(G_v) centralises N, so Z(G_v) ≤ C_P(N) = Z(N) (F8).
   - Also m(G_v) = m(N) (F17), and both groups are CD tops, so |G_v||Z(G_v)| = |N||Z(N)|. Hence
     [Z(N) : Z(G_v)] = 2.
   - W ⊄ Z(G_v) because C_W(G_v) = W^v ≠ W (d = 1). So Z(N) = Z(G_v)W, and Z(G_v)² = Z(N)².
3. **Descent.** J := Z(X)² is therefore one subgroup for X = M, N, G_1, G_2, G_3, given by the iso-invariant rule
   ℧₁∘Z. It is normal in P (characteristic in N), and J ≤ Z(D) ≤ D. By F13 and minimality, J = 1. So every centre
   is elementary: Z(D) = Ω₁Z(D) = S, Z(M) = U, Z(N) = W, and Z(G_v) = B(G_v) = W^v (F8).
4. **The rank-one identity.** W^v contains R, which has codimension r = 1 in W, and W^v itself has codimension
   d = 1 in W. So W^v = R.
5. **Z(P).** Z(P) ≤ C_P(N) = Z(N) ≤ G_v and Z(P) centralises G_v, so Z(P) ≤ Z(G_v) = R = Ω₁Z(P). Hence Z(P) = R.
6. **Dimensions.** These come from s = 2, r = 1 and F11. Finally m(X) = |X||Z(X)| = |D||S| for each X. ∎

## 2. Lemma 2 (everything above D is read off the module S)

**Statement.**
- C_P(D) = S.
- P/D ≅ C₄ × C₂² acts on S through commuting operators τ (from t) and α_v (from m_v).
- The fixed spaces are S^P = R, S^M = U, S^N = W and S^{G_v} = R.
- For D ≤ Y ≤ X with X ∈ {M, N, G_v}: w_X(Y) = |Y||S^Y|, and Y ∈ 𝒞(X) ⇔ |Y/D|·|S^Y| = |S|.

**Proof.**
- F7 gives C_P(D) ≤ N. Moreover |D||C_N(D)| ≤ m(N) = |D||S| and S ≤ C_N(D), so C_N(D) = S.
- The fixed spaces: S^X = S ∩ C_P(X), and Lemma 1 gives the centres. ∎

## 3. Lemma 3 (b = 2 replacement for the cover lemma on the cyclic side)

Put N₂ = D⟨t²⟩ and T = τ − 1.

**Statement.**
- N₂ ∈ 𝒞(N) and [S : S^{t²}] = 2.
- T has Jordan type (3, 1^{n−3}) on S (n = dim S): ker T = W, ker T² = S^{t²} is a hyperplane, and T³ = 0.
- T²S = ⟨e⟩ with e ∈ R, and T(U) = ⟨e⟩.

**Proof.**
1. **Membership.** The normalised weight of N₂ is 2|S^{t²}|/|R| ≤ m(N) = 8. Also S^{t²} ⊋ S^t = W: if
   ker T² = ker T for the nilpotent operator T, then T = 0, but S^t = W ≠ S. So |S^{t²}| = 4|R| and N₂ is a
   member.
2. **Jordan type.** The kernel dimensions of T, T², T³ are n−2, n−1 and n. So T has n−2 blocks, of which exactly
   one has size ≥ 2 and exactly one has size ≥ 3. That gives one block of size 3.
3. **The line ⟨e⟩.** V commutes with τ, so the line T²S = ⟨e⟩ is V-invariant and hence V-fixed. Also e ∈ ker T = W.
   So e ∈ W ∩ U = R.
4. **T(U).** Take u ∈ U∖R. Then Tu = [u,t] ∈ [U,P] ≤ R, so Tu is nonzero and lies in ker T ∩ TS. That
   intersection is the line T²S, because T has rank one on the plane TS. Hence Tu = e. ∎

GAP check (`L2/o8_chain.g`):
- **Search.** All groups X of order 32 and 64, and every 7th group of order 128. For each, every normal D with
  X/D ≅ C₄, C_X(D) = Z(D) elementary, and |D||Z(D)| = |X||Z(X)| = m(X).
- **Result.** 13 configurations. In every one, D⟨t²⟩ ∈ 𝒞(X), with ([S:S^t], [S:S^{t²}]) = (4, 2). There were 0
  failures.

## 4. Lemma 4 (a rank-one line exists)

**Statement.** Some v has [S : S^{m_v}] = 2, equivalently H_v ∈ 𝒞(M).

**Proof.**
1. **Equal lengths.** By the equal-length identity of c4 H2.3 (CLOSED-VERIFIED; D ⊴ X, m(D) = m(X), H_D = D,
   H_X = X), ℓ(𝒞(X)) = ℓ(𝒞(D)) + 2ℓ_{𝒞(X)}[D, X] for X = M, N. M ≅ N gives ℓ(𝒞(M)) = ℓ(𝒞(N)).
2. **Length on each side.** Lemma 3 gives ℓ_N[D, N] = 2 via the chain D < N₂ < N. So ℓ_M[D, M] = 2, and some H_v
   lies in 𝒞(M). By Lemma 2 this means 2|S^{m_v}| = |S|. ∎

This is the b = 2 analogue the hint asks for. For b = 1, H2.1 forbids line members and gives a contradiction. For
b = 2 it only *forces* a rank-one line.

## 5. Lemma 5 (shape of a rank-one line)

**Statement.** Suppose A = α_v − 1 has rank one, so A s = λ(s)a. Then:
- a = z_v := [w, m_v] ∈ Z ≤ R, where Z = [W,P] is the plane of H2.7;
- λ vanishes on TS (so TS ≤ S^{m_v}), and λ(w) = 1;
- AT = TA = 0;
- U ≤ ker λ.

**Proof.**
1. **Ta = 0.** From AT = TA we get λ(Ts)a = λ(s)Ta for every s. Taking λ(s) = 1 gives Ta ∈ ⟨a⟩. But Ta = a would
   give a = T³a = 0. So Ta = 0.
2. **λ∘T = 0.** The identity then reads λ(Ts)a = 0 for all s, so λ∘T = 0.
3. **The image line.** N centralises W, so A w = [w, m_v] = z_v, and z_v ≠ 0 because W^{G_v} = R. Hence a = z_v.
4. **The last two claims.** AT = TA = 0 follows from steps 1–2. U ≤ ker λ holds because S^V = U. ∎

## 6. Lemma 6 (at most two rank-one lines)

**Statement.** If lines v₁ and v₂ are both rank-one, then α_{v₁}α_{v₂} − 1 = A₁ + A₂ has rank 2. So the third line
is not rank-one.

**Proof.**
1. **A₁A₂ = 0.** A₁A₂ s = λ₂(s)λ₁(z₂)z₁ = 0, because z₂ ∈ R ≤ ker λ₁.
2. **Rank 2.** z₁ ≠ z₂ (H2.7: the z_v are the three nonzero vectors of Z). Also λ₁ ≠ λ₂, since
   ker λ₁ ∩ ker λ₂ = U has codimension 2. Hence A₁ + A₂ has rank 2. ∎

Module-level consistency: an explicit F₂-model satisfies every constraint of Lemmas 1–6 at the level of S. Take
S = R ⊕ ⟨s₁, s₂, w⟩ with T: s₁ → s₂ → e ∈ R, A = λ⊗z₁, and B with B s₁ ∈ R, B w = z₂. So **no contradiction can come
from the action on S = Z(D) alone.** A proof must use subgroups not containing D, or the isomorphisms themselves.

## 7. Refined split of O8 (exhaustive by Lemmas 4 and 6)

- **O8a (OPEN): exactly one rank-one line v₀.**
  - H_{v₀} ∈ 𝒞(M) and H_v ∉ 𝒞(M) for v ≠ v₀.
  - In 𝒞(G_{v₀}) the members above D are D, N₂, N, G_{v₀}, H_{v₀} and D⟨t², m_{v₀}⟩. D⟨t m_{v₀}⟩ and
    D⟨t² m_{v₀}⟩ are members iff z_{v₀} = e.
- **O8b (OPEN): exactly two rank-one lines.**

Each sub-branch can be split further by the position of e = T²S ∈ R relative to the plane Z = [W, P]: e ∉ Z,
e = z_v for a rank-one v, or e = z_v for a rank-two v. This is an exhaustive refinement. It distinguishes the lines,
and so the overgroups, at the level of D-intervals, but D is not intrinsic to G_v. Turning this asymmetry into a
contradiction is the open step.

**Suggested next tools:**
- the transported member f(D) ∈ 𝒞(N) and the C₄-type member f⁻¹(D) ∈ 𝒞(M), with D f(D) ∈ {N₂, N};
- the H2.10 Frattini deficit (Φ(P) ≠ Φ(N)Z). It would close the leaf if one could show [N, M] ≤ Φ(N)Z, using
  exterior involutions F4.

## 8. Lean-facing summary

O8 ⇒ (Lemmas 1–6, all proved informally from H2.9, H2.3, H2.7, F7, F8, F11, F13 and F17) ⇒ O8a ∨ O8b, both OPEN.
Lemma 1 is the cheapest Lean target: it is a descent by ℧₁(Z(·)) plus H2.9. Lemmas 3, 5 and 6 are pure F₂-linear
algebra once Lemma 2 is in place.

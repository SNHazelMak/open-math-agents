# leaf_O1 (plane transport, r = 2): uniform-proof attempt, round L2

**Status: NOT PROVED.** O1 is split into four exhaustive sub-branches below. Three are closed with full informal
proofs (O1a, O1b, O1c). One is OPEN (O1d), and it is strictly smaller than O1.

The only citations used are accepted results: c4/test1 H2.3 and H2.6 (referee: accept / minor), c3/test1 H5.1, H5.3
and H5.4 (accept), and CASETREE facts F3, F8, F11, F13 and F17. Nothing from the do-not-cite lists is used. The
"P4 pinning principle" is not cited; Lemma 3 below re-proves the part that is needed.

## 0. Lean faithfulness

`leaf_O1 (w) (c : w.Branch 2 2) (plane : w.HM ⊔ w.N = ⊤) (middle : w.imageN = 2) : False` (Skeleton.lean ~l.815).

- `Branch 2 2` extends `Safe`: minimum witness, `M ⊔ N = ⊤`, `W ≤ D`, `moving : ¬ HM ≤ D`, `Rank 2 2`.
- `d` is a lineMax (maximum over the three G_v). By F11 d does not depend on v, so the max is harmless.
- `imageN = D.relIndex (HN ⊔ D)`, i.e. |H_N D / D| = 2.

This is exactly the CASETREE O1 row: r = d = 2, H_M ≰ D, H_M N = P, |H_N D/D| = 2. **Faithful.**

## 1. Notation and known structure (all citable)

P is a minimum witness with MN = P, D = M ∩ N, W ≤ D and r = d = 2. Also H_M ≰ D, H_M N = P and |H_N D/D| = 2.

- f : M → N is a fixed isomorphism.
- U = Ω₁Z(M), W = Ω₁Z(N), R = Ω₁Z(P) = U ∩ W, S = Ω₁Z(D).
- For X ∈ {D, M, N, G_v}, 𝒞(X) is the CD lattice, H_X its top and K_X its bottom.
- t ∈ N generates N/D ≅ C₄. m_v ∈ H_v ∖ D, where H_v = M ∩ G_v and G_v = N⟨m_v⟩.

From c4 H2.3/H2.6 and c3 H5.3/H5.4 (b = 1, s = 2, q = 4 in this branch):

1. m(D) = m(M) = m(N) = m(G_v) = m(P). 𝒞(G_v) = 𝒞(N), so H_{G_v} = H_N and K_{G_v} = K_N.
2. A := H_D and C := K_D. C is elementary abelian, and S = UW with [S : U] = 4.
3. H_M ∩ D = A and M = D·H_M. M/A = D/A × H_M/A with H_M/A ≅ C₂².
4. C = K_M S = K_M K_N, and [C : K_M] = [C : K_N] = 4. With I := K_M ∩ K_N: U ≤ I, K_N = IW, S ≤ K_N.
5. L := H_N ∩ D, with [L : A] = [H_N : L] = 2 and H_N/A ≅ C₂².
6. [C, H_M] = [W, H_M] ≤ R and [C, H_N] ≤ I.
7. d = r = 2 gives W^v := C_W(G_v) = R for every v. So m_v − 1 maps W/R injectively into R.
8. A = C_M(C) = C_N(C). A is a coatom of 𝒞(M) and of 𝒞(N): no member lies strictly between A and H_M, or between A
   and H_N.
9. [U, t] ≤ R has dimension 2, with C_U(t) = R.

Two consequences used below:

- m_v centralizes K_M, because K_M = C_M(H_M) and m_v ∈ H_M. In particular m_v centralizes I.
- K_M, K_N and I are normal in P: K_M and K_N are characteristic in normal subgroups, and I is their intersection.

## 2. Lemmas (proved)

### Lemma 1 (CD data of H_v)
For every v: m(H_v) = m(D) and 𝒞(H_v) = 𝒞(D). Hence A and C are characteristic in H_v, and
H_v/A = D/A × ⟨m_v A⟩ ≅ D/A × C₂.

*Proof.*

Step 1: [S : C_S(g)] = 4 for every g ∈ H_v ∖ D.
- Write g = x·m_v with x ∈ D. Since S ≤ Z(D), g acts on S as m_v does.
- m_v ∈ M centralizes U = Ω₁Z(M).
- W is characteristic in N ⊴ P, and G_v = N⟨m_v⟩ with N centralizing W. So C_W(m_v) = W^v = R ≤ U.
- For uw ∈ S (u ∈ U, w ∈ W): (uw)^{m_v} = uw ⇔ w^{m_v} = w ⇔ w ∈ R. So C_S(m_v) = UR = U, which has index 4 in S.

Step 2: exterior pairs are never optimal. Let X, Y ≤ H_v commute elementwise. Put ε_X = 1 if X ≰ D (else 0), and
likewise ε_Y. Put X' = (X ∩ D)S and Y' = (Y ∩ D)S.
- X' and Y' lie in D and commute, since S is central in D.
- If ε_Y = 1, then X ∩ S is centralized by some g ∈ Y ∖ D, so |X ∩ S| ≤ |S|/4 by Step 1. Symmetrically for Y ∩ S.
- So |X'||Y'| = |X∩D||Y∩D||S|²/(|X∩D∩S||Y∩D∩S|) ≥ (|X|/2^{ε_X})(|Y|/2^{ε_Y})·4^{ε_X+ε_Y} = 2^{ε_X+ε_Y}|X||Y|.
- Hence a pair with a member outside D is never optimal, and m(H_v) = m(D). (m is the maximum of |X||Y| over
  commuting pairs; optimal pairs are mutual centralizers.)

Step 3: the lattices agree.
- An optimal X has X ≤ D and C_{H_v}(X) ≤ D. So C_{H_v}(X) = C_D(X) and X ∈ 𝒞(D).
- Conversely, X ∈ 𝒞(D) gives |X||C_{H_v}(X)| ≥ m(D) = m(H_v), so X ∈ 𝒞(H_v).
- A = H_{H_v} and C = K_{H_v} are therefore characteristic in H_v.

Step 4: the quotient. [D, m_v] ≤ D ∩ H_M = A and m_v² ∈ D ∩ H_M = A. ∎

### Lemma 2 (transport of D; structural, not used for the closures)
Let Y := f(D), Q := f(A) and X := f⁻¹(D).

(a) Y ⊴ N, N/Y ≅ C₂², YH_N = N and Y ∩ H_N = Q.
- Use f(H_M) = H_N, which holds because H is an iso-invariant rule.
- f(D·H_M) = N and f(D ∩ H_M) = Q.

(b) Q ≠ A, Q is a coatom of 𝒞(N), and QA = H_N.
- Q ≠ A: if f(A) = A, then f induces M/A ≅ N/A. But Φ(M/A) = Φ(D/A), since H_M/A is elementary abelian and
  central. On the other side Φ(D/A) ≤ Φ(N/A) because D ⊴ N, and t²A ∈ Φ(N/A) ∖ D/A. So |Φ(M/A)| < |Φ(N/A)|,
  a contradiction.
- QA lies in 𝒞(N) and strictly above Q, so QA = H_N.

(c) YD = N, LY = N, XD = M and f⁻¹(L)·D = M.
- YD = N: H_N D = D⟨t²⟩, and N = Y H_N ≤ Y D⟨t²⟩ = YD.
- LY = N: QL = H_N, so |Q ∩ L| = |A|/2. Since L ≤ H_N, L ∩ Y = L ∩ Q, so [L : L ∩ Y] = 4 = [N : Y].
- The statements for X follow by applying f⁻¹.

(d) M/X ≅ N/D ≅ C₄ and X ≅ D. By Lemma 1, 𝒞(f(H_v)) = f(𝒞(D)) = {members of 𝒞(N) between f(C) and Q}. ∎

### Lemma 3 (equal H_v give a smaller witness; valid for EVERY witness)
If H_1 ≅ H_2 ≅ H_3, then (M; X, D) with X = f⁻¹(D) is a witness. Since |M| < |P|, this contradicts minimality.

*Proof.* Check the four witness conditions for (M; X, D):
- D ⊴ M.
- X = f⁻¹(D) ⊴ M, because D ⊴ N.
- M/X ≅ N/D ≅ C₄, by f and F3.
- M/D ≅ C₂² (F3).
- X ≅ D, via f.
- The subgroups strictly between D and M are exactly the three H_v (F3), and they are pairwise isomorphic by
  hypothesis. ∎

(The hypotheses of O1 are not used here.)

### Lemma 4 (deep commutator transport)
Define the iso-invariant rules Λ₁(Z) = [K_Z, Z] and Λ_{k+1}(Z) = [Λ_k(Z), Z]. Then:

(i) Λ₁(N) = [I, N] ≤ I. Moreover Λ₁(N) = [I, P] ⊴ P, and Λ_k(N) ≤ I for all k ≥ 1.
- K_N = IW, and W is central in N.
- I ⊴ P, and m_v centralizes I for every v.

(ii) Λ₁(G_v) = Λ₁(N)·[W, m_v], with [W, m_v] ≤ R ≤ Z(P).
- K_{G_v} = K_N is abelian and normal in P.
- For the abelian normal subgroup K := K_N, the commutator [K, ⟨N, m_v⟩] = [K, N][K, m_v], because both factors are
  normal in P. (Use [k, gh] = [k, h][k, g]^h and normality.)
- [K_N, m_v] = [IW, m_v] = [W, m_v], since m_v centralizes I.

(iii) Λ_k(G_v) = Λ_k(N) for all k ≥ 2.
- Λ₂(G_v) = [Λ₁(N)[W, m_v], G_v] = [Λ₁(N), G_v], because [W, m_v] is central.
- [Λ₁(N), G_v] = [Λ₁(N), N][Λ₁(N), m_v] = Λ₂(N), because Λ₁(N) ≤ I is centralized by m_v.
- Induct on k using (i).

(iv) Λ₁(M) = [K_M, D] = [C, D] = Λ₁(D).
- M = D·H_M, and H_M centralizes K_M.
- C = K_M S with S ≤ Z(D).

(v) Λ₁(N) ⊇ [U, t] ≠ 1, because U ≤ I ≤ K_N.

(vi) |Λ_k(M)| = |Λ_k(N)| for all k, via f.

GAP sanity check of the module identity (ii)/(iii) is in §4.

## 3. Refined split of O1 (exhaustive)

**O1a: H_1 ≅ H_2 ≅ H_3.** CLOSED by Lemma 3.

**O1b: not O1a, and for some k ≥ 2, Λ_k(N) ≠ 1 and Λ_k(M) is comparable with Λ_k(N)** (one contains the other).
CLOSED.
- Lemma 4(vi) gives equal orders, so comparability forces J := Λ_k(M) = Λ_k(N) ≠ 1.
- Lemma 4(iii) gives Λ_k(G_v) = J for all v.
- Apply F13 with Θ = Ψ = Λ_k. P/J is a smaller witness, contradicting minimality.

**O1c: not O1a/O1b, dim R = 2, and [C, D] is comparable with [I, N].** CLOSED.
- [U, t] ≤ R has dimension 2 (fact 9), so [U, t] = R. By Lemma 4(v), R ≤ Λ₁(N).
- [W, m_v] ≤ R, so Lemma 4(ii) gives Λ₁(G_v) = Λ₁(N) for all v.
- Λ₁(M) = [C, D] (Lemma 4(iv)) and Λ₁(N) = [I, N] (Lemma 4(i)) have equal orders. Comparability makes them equal,
  and the common value is nontrivial by (v).
- F13 with Θ = Ψ = Λ₁ gives the contradiction.

**O1d (OPEN): everything else.** The OPEN branch carries these hypotheses:
- the H_v are not all isomorphic;
- for every k ≥ 2, either Λ_k(N) = 1 or Λ_k(M) and Λ_k(N) are incomparable;
- if dim R = 2, then [C, D] and [I, N] are incomparable. If dim R ≥ 3, no condition on level 1.

In O1d, let c be the K-length (the least c with Λ_c(N) = 1); by Lemma 4(v), c ≥ 2.
- If c ≥ 3, then Z := Λ_{c−1}(N) ≤ I ∩ Z(P), since it is centralized by N and by every m_v. Also Z ≠ Λ_{c−1}(M) and
  the two are incomparable.
- In this case the natural next step is a rule on M producing Z. Candidates: Λ_{c−1}(M) ∩ Z(P) or Z(M) ∩ Λ_*.
- Suggested further split of O1d:
  - O1d-1: commuting atoms (E_N ≤ A, [A : C] ≥ 16) versus O1d-2: non-commuting atoms (class(H_X) ≤ 2, Φ(H_X) ≤ R,
    dim R ≥ 3).
  - Crossed with c = 2 versus c ≥ 3.
  - When c = 2: Λ₁(N) = [I, N] is central in P, and Λ₁(M) = [C, D] ≠ [I, N].

**What failed.** I tried to show [K_M, M] ⊆ [K_N, N] directly. It is wrong: K_M ≠ I·U in general, and [C, D] need not
lie in I.

**Relation to O5 (r = 1).**
- Lemmas 3 and 4(i)–(iii) use only: K_{G_v} = K_N, K_N = I·W, m_v centralizes I, and [W, m_v] ≤ Z(P). So they transfer
  to O5 wherever those facts hold there.
- Lemma 1 needs [S : C_S(m_v)] ≥ 4. With r = 1, s may be 1, and then this fails. So the O1c/O1d analysis does not
  transfer verbatim.

## 4. GAP checks (lean/L2/o1_tests.g)

- **T1.** For every group H of order 16 or 32 and every maximal D ≤ H with [S : C_S(x)] ≥ 4 (S = Ω₁Z(D),
  x ∈ H ∖ D), check that m(H) = m(D) and 𝒞(H) = 𝒞(D). This is Lemma 1 in the abstract form proved.
- **T2.** For every group P of order 32 or 64, every abelian normal K, every normal N, and every class representative
  m ∉ N with [K, N] ≤ C_K(m) and [K, m] ≤ Z(P), check:
  - [K, ⟨N, m⟩] = [K, N][K, m];
  - [K, ⟨N, m⟩, ⟨N, m⟩] = [K, N, N].

  This is Lemma 4(ii)/(iii).

Results: see the end of this file.

### Results

- **T1** (orders 16, 32): only 1 configuration met the hypothesis [S : C_S(x)] ≥ 4, and it showed 0 failures. This is
  weak evidence. A larger run at order 64 did not fit the 10-minute limit.
- **T2**: the run timed out (exit 124) at order 32 before printing anything, because the loops are too naive. **No
  computational evidence for Lemma 4.** Lemma 4 rests on its written proof, which uses only standard commutator
  identities for abelian normal subgroups.

Suggested next step: a cheaper T2 that takes only K = K_N-like subgroups and m from P ∖ N up to N-cosets.

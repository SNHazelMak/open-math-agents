# leaf_O3_II_na: uniform-proof attempt (L3, cycle 2)

**Status: PARTIAL.** The leaf is split exhaustively into two sub-branches according to whether
D₀ := D ∩ f⁻¹(D) is normal in P.

- **II.na.1 (D₀ ⊴ P): CLOSED.** The Key Lemma below proves it. The Key Lemma does not use that D is nonabelian
  and does not use any Chermak–Delgado (CD) facts, so it also gives a second, short proof of O3.II.ab.
- **II.na.2 (D₀ not normal in P): OPEN.** Several equivalent forms and necessary conditions are recorded below.
  This sub-branch is empty in every small configuration GAP tested (see the GAP section).

Lean statement (Skeleton.lean): `leaf_O3_II_na (w) (c : w.Branch 2 1) (moves) (allP : w.HP = ⊤) (f : w.M ≃* w.N)
(lo : w.D < w.transportedJoin f) (hi : w.transportedJoin f < w.N) (na : ¬ w.abelianD) : False`.

Sources used:
- the witness data (D = M ∩ N, P = MN, M/D ≅ C2², N/D ≅ C4 = ⟨tD⟩, P/D ≅ C4 × C2²);
- the isomorphism f: M ≅ N;
- **F4** (CASETREE: in a minimum witness every G_v∖N contains an involution; CLOSED-VERIFIED).

Nothing on the do-not-cite lists is used.

## Notation

- V = M/D = {0, v0, v1, v2}. For v ≠ 0, H_v = D⟨m_v⟩ ≤ M and G_v = N⟨m_v⟩ (G_v/D ≅ C4 × C2).
- D_* := f⁻¹(D), which is normal in M with M/D_* ≅ N/D ≅ C4.
- E := f(D), which is normal in N.
- Case II (hypotheses lo and hi, where transportedJoin f = D ⊔ f(D)): D < DE < N. Since N/D ≅ C4, this forces
  DE = N₂ := D⟨t²⟩, the unique subgroup of index 2 in N containing D.
- Pull back along f. f⁻¹(N₂) = f⁻¹(D)·f⁻¹(E) = D_*D. This is a subgroup of index 2 in M containing D, so
  D_*D = H_{v0} for a unique v0.
- D₀ := D ∩ D_* has index 2 in both D and D_*. H_{v0}/D₀ ≅ C2², and its three order-2 subgroups are D, D_* and C.
- Choose m_{v0} ∈ D_*∖D₀. Then H_{v0} = D⟨m_{v0}⟩ (allowed, because D_* ⊄ D).
- D₀ is normal in M, as the intersection of two normal subgroups of M.

## Lemma 1 (squares in M)

**Statement.**
1. For v ∈ {v1, v2}: m_v² ∈ D∖D₀. In particular M∖H_{v0} contains no involution.
2. m_{v0}² ∈ D₀.
3. For m ∈ M and d ∈ D: (md)² ≡ m² (mod D₀).

**Proof.**
1. M/D_* ≅ C4 has a unique subgroup of index 2. That subgroup contains (and equals) H_{v0}/D_*.
   - An element m ∈ M∖H_{v0} therefore generates M/D_*, so m² ∉ D_*.
   - Also m² ∈ D, because M/D is elementary. So m² ∈ D∖D₀, and m² ≠ 1.
2. m_{v0} ∈ D_*, and m_{v0}² ∈ D because M/D is elementary. So m_{v0}² ∈ D_* ∩ D = D₀.
3. D/D₀ has order 2 and D₀ ⊴ M, so D/D₀ is central in M/D₀. Then (md)² = m²·d^m·d ≡ m²d² ≡ m² (mod D₀),
   since d² ∈ D₀. ∎

## Lemma 2 (where the exterior involutions live)

**Statement.** For every v, the involutions of G_v∖N lie in m_vD ∪ t²m_vD. The involutions of N lie in D ∪ t²D.

**Proof.** G_v/D = ⟨tD⟩ × ⟨m_vD⟩ ≅ C4 × C2. The cosets tm_vD, t³m_vD, tD and t³D have order 4 in P/D, so they
contain no involutions. ∎

## Lemma 3 (X ≤ D₀)

**Statement.** X := [D, M]D² ≤ D₀. Moreover X ⊴ P.

**Proof.**
1. f(X) = [E, N]E².
2. [E, N] ≤ N' ≤ D, because N/D is abelian.
3. E ≤ N₂ and [N₂ : D] = 2, so E² ≤ D.
4. Hence f(X) ≤ D, that is, X ≤ D_*. Also X ≤ D, so X ≤ D₀.
5. X is normal in P because D and M are. ∎

This lemma is not needed for the Key Lemma, but it is used in the reformulations.

## KEY LEMMA (closes II.na.1)

**Statement.** In Case II, if D₀ = D ∩ f⁻¹(D) is normal in P, then F4 fails. Hence this case cannot occur in a
minimum witness.

**Proof.**

*Step 1: structure of P/D₀.*
- D/D₀ ≅ C2 is a normal subgroup of the p-group P/D₀, so it is central in P/D₀.
- P' ≤ D, because P/D is abelian. Hence [P, P'] ≤ [P, D] ≤ D₀, and P/D₀ has class ≤ 2.
- For y ∈ P: [t², y] = [t, y]^t·[t, y] ≡ [t, y]² ∈ D² ≤ D₀ (mod D₀).
- So t² is central mod D₀. Every s ∈ t²D is therefore central mod D₀, and s² = t⁴·d² ≡ t⁴ (mod D₀).
- Put σ := t⁴D₀ ∈ D/D₀. Note t⁴ ∈ D, since tD has order 4.

*Step 2: squares of the relevant cosets.*
- Let λ: D → F2 be the homomorphism with kernel D₀.
- For x = t²·g with g ∈ m_vD: by Step 1 and Lemma 1(3), x² ≡ σ·m_v² (mod D₀).
- By Lemma 1(1, 2): λ(m_v²) = 1 for v ≠ v0 and λ(m_{v0}²) = 0.
- An involution x satisfies λ(x²) = 0. Hence:
  - m_vD contains no involution if λ(m_v²) = 1;
  - t²m_vD contains no involution if λ(σ) + λ(m_v²) = 1;
  - t²D contains no involution if λ(σ) = 1.

*Case λ(σ) = 0.*
- Take v = v1. Then λ(m_{v1}²) = 1, so neither m_{v1}D nor t²m_{v1}D contains an involution.
- By Lemma 2, G_{v1}∖N has no involution, which contradicts F4.

*Case λ(σ) = 1.*
- t²D has no involution, so by Lemma 2 every involution of N lies in D.
- Applying f⁻¹: every involution of M lies in f⁻¹(D) = D_*.
- In particular every involution of D lies in D₀, so i(D) = i(D₀). Here i(·) denotes the number of involutions.
- D_* ≅ D via f, so i(D_*) = i(D) = i(D₀). Hence D_*∖D₀ contains no involution.
- The set C∖D₀ ⊆ M∖D_* contains no involution either, since all involutions of M lie in D_*.
- So m_{v0}D = H_{v0}∖D = (D_*∖D₀) ∪ (C∖D₀) has no involution.
- Also λ(σ) + λ(m_{v0}²) = 1 + 0 = 1, so t²m_{v0}D has no involution.
- By Lemma 2, G_{v0}∖N has no involution, which contradicts F4. ∎

**Remarks.**
1. The Key Lemma uses only Case II, M ≅ N via f, the shape of P/D, and F4. It does not use that D is nonabelian,
   CD theory, or minimality beyond F4.
2. It therefore also closes **O3.II.ab**. If D is abelian, then D is elementary (O3.4), so
   [D, P] ≤ U ≤ D_*. Here [D, M] ≤ ⟨z_v⟩ ≤ R and [D, t] = (t − 1)S = (t − 1)U ≤ U, since t is trivial on W
   (O3.5), and U = Z(M) ≤ D_* (O3.7: S ∩ S' = U·W^{v0} ⊇ U). Hence D₀ ⊇ [D, P] and D₀ ⊴ P. This is a second proof of the L2 review closure.
3. The lemma holds for every isomorphism f′: M → N that lands in Case II. So in the open sub-branch,
   D ∩ f′⁻¹(D) is non-normal for **every** such f′ (equivalently, for every D_* in the Aut(M)-orbit of f⁻¹(D)
   with DD_* < M).

## Equivalent forms of the split condition

D₀ ⊴ P holds if and only if each of the following holds:
- (a) t normalizes D₀. (M already normalizes D₀, and P = M⟨t⟩.)
- (b) [D, t] ≤ D₀, equivalently [D, t] ≤ D_*.
  - Reason: D/X is an F2[t]-module with t unipotent, and D₀/X is a hyperplane. A unipotent map preserves a
    hyperplane H iff (T − 1)V ⊆ H, because the induced map on V/H ≅ F2 is the identity.
- (c) [D, P]D² ≤ D₀. (Use Lemma 3 together with (b).)
- (d) D₀ contains a P-normal Y with D/Y central and elementary in P/Y. (If such a Y exists, D₀/Y is a hyperplane
  of a central section, hence normal; conversely take Y = D₀.)

Sufficient conditions, each of which puts the configuration in II.na.1 and is therefore closed:
- (e) D₀ = Φ(H_{v0}). Then D₀ is characteristic in H_{v0} ⊴ P. Note that always Φ(H_{v0}) ≤ D₀, because
  H_{v0}/D₀ ≅ C2².
- (f) D_* ⊴ P, or C ⊴ P. Then D₀ = D ∩ D_* = D ∩ C is normal.
- (g) t acts trivially on D/X.

## The open sub-branch II.na.2: D₀ not normal in P

The defining condition: [D, t] ⊄ D_*. Consequences:
- d(H_{v0}) ≥ 3, by (e).
- Neither D_* nor C is normal in P.
- t acts nontrivially on D/X.

Data available in this sub-branch (modulo Y := ⋂_i D₀^{t^i}, which is P-normal and contains X):
- D/Y is elementary and central in M/Y. t acts on it by a unipotent T ≠ 1.
- q(v) := m_v² mod Y is a quadratic map V → D/Y with polar form b(u, v) = [m_u, m_v] mod Y, and q(V) ∪ b(V, V) ⊆ Fix(T).
  (Conjugation by t sends m_v to m_v·d, and (m_vd)² ≡ m_v².)
- For every λ_i := λ∘T^i (the functionals with kernels D₀^{t^i}): λ_i(q(v)) = 1 for v ≠ v0, λ_i(q(v0)) = 0,
  and λ_i(b) = 0. Thus M' ≤ D₀^{t^i}.
- Square formula: for x = t²m_vd, x² ≡ σ + q(v) + c(v) + (T² + 1)d (mod Y), where σ = t⁴ and
  c(v) = [m_v, t²] (linear in v, modulo I₂ := (T² + 1)(D/Y)). For x = t²d: x² ≡ σ + (T² + 1)d.
- F4 therefore requires, for v ∈ {v1, v2}: σ + q(v) + c(v) ∈ I₂. This holds because q(v) ≢ 0, so m_vD has no
  involution, and the involution of G_v∖N must lie in t²m_vD.
- Taking the sum over v1 and v2: q(v0) + b(v1, v2) + c(v0) ∈ I₂.

The Key Lemma argument breaks here because λ need not vanish on I₂, and T ≠ 1 means t² need not be central mod D₀.

A further optional subdivision (from the L2 module side):
- **α:** S ⊆ D₀. Then Z(D₀) ⊇ SS_*.
- **β:** S ⊄ D_*. Then D = SD₀, and S ∩ D_* = UW^{v0} is t-invariant.

In β, [S, t] ⊆ (t − 1)S ≤ U ≤ D_*, so the obstruction [D, t] ⊄ D_* must come from D₀ itself: [D₀, t] ⊄ D_*.
Neither α nor β has been closed.

## GAP evidence (L3/o3IIna_lemma.g)

`O3Test(n, from, to)` works as follows:
- It enumerates groups P of order n, with D, M, N such that P/D ≅ C4 × C2², M/D ≅ C2², N/D ≅ C4, M ∩ N = D and M ≅ N.
- For each D_* in the Aut(M)-orbit of f⁻¹(D) it checks:
  - Lemma 3 (X ≤ D_*);
  - Lemma 1 (I1: all involutions of M lie in DD_*, in Case II);
  - the Key Lemma: whenever D₀ ⊴ P in Case II, the three sets G_v∖N do not all contain an involution.

| order | ids | configs | Case II instances | Xfail | I1fail | D₀ ⊴ P | D₀ ⊴ P with F4 | D₀ not normal | not normal with F4 |
|---|---|---|---|---|---|---|---|---|---|
| 32 | all 51 | 32 | 64 | 0 | 0 | 64 | 0 | 0 | 0 |
| 64 | all 267 | 264 | 936 | 0 | 0 | 936 | 0 | 0 | 0 |
| 128 | 1–300 | 72 | 240 | 0 | 0 | 240 | 0 | 0 | 0 |
| 128 | 301–2328 | not finished (hit the 560 s time limit) | | | | | | | |

- No "LEMMA FAIL" occurred.
- In every Case II instance found, D₀ was normal in P, so the open sub-branch II.na.2 was empty in all tests.
- These configurations do not impose the CD conditions of the witness, so they are a superset of the real cases.

## Lean encoding hints

Define
`Dstar : Subgroup P := Subgroup.map w.M.subtype ((w.D.subgroupOf w.N).comap f.toMonoidHom)`,
then split inside `leaf_O3_II_na` with `by_cases h0 : (w.D ⊓ Dstar).Normal`.

Ingredients for II.na.1:
1. index facts: [M : D] = 4 with M/D elementary, N/D cyclic of order 4 (from `Branch 2 1` / skeleton API);
2. Lemma 1 via the cyclic quotient M/D_* (transport of N/D through f);
3. the class-2 computation mod D₀ (only [t², y] ∈ D₀ and (md)² ≡ m²);
4. the involution count i(D_*) = i(D) via f, plus `Finset.card` of involutions;
5. F4 from the skeleton (exterior-involution fact) applied at v1 and at v0.

Then II.na.2 remains a `sorry` with hypothesis `¬ D₀.Normal`.

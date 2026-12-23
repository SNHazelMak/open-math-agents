# leaf_O3: uniform-proof attempt (L2)

**Status: NOT PROVED.** We prove a set of structure theorems (O3.1 to O3.7) and split O3 exhaustively into
Case I and Case II. The sub-branch (Case I, D abelian) is **closed**. Three sub-branches remain OPEN:
**O3.I.na** (Case I, D nonabelian), **O3.II.ab** (Case II, D abelian) and **O3.II.na** (Case II, D nonabelian).

Lean statement: `leaf_O3 (w : Witness P) (c : w.Branch 2 1) (moves : ¬ w.HP ≤ w.N) (allP : w.HP = ⊤) : False`.
It matches the informal branch: (r,d) = (2,1), H_P = P, minimum witness, Case 2 (H_P ⊄ N).
Every argument below uses only the witness data, c3 H5.5/H5.6, F13 (descent by a uniform characteristic
rule), and the r6 YES descent theorem from CONTEXT. Nothing on the do-not-cite lists is used.

## Notation
- m(X) = max |A||C_X(A)| is the Chermak–Delgado (CD) measure, 𝒞(X) is the CD lattice and H_X is its largest member.
- Subgroups: D < M, N < P with M/D ≅ C2², N/D ≅ C4 = ⟨tD⟩, and P/D = Q ≅ C4 × C2².
- G_v (v ∈ V∖0, where V = M/D) are the three remaining index-2 overgroups, and H_v = M ∩ G_v.
- Centres: S = Z(D), U = Z(M), W = Z(N), R = Z(P).
- f: M → N is the witness isomorphism.

## O3.1 Equal measures (from c3 H5.5/H5.6, s ≥ 2 since r = 2)
- m(P) = m(M) = m(N) = m(D) = m(G_v), and H_X = X for X ∈ {P, M, N, D, G_v}.
- H_D = D holds because H_M ∩ D = H_D.
- Therefore m(X) = |X||Z(X)|, and |W| = |U| = 4|R|, |Z(G_v)| = 2|R|, |S| = 16|R|.

## O3.2 Members and the interval lemma
**Claim.** Let X ⊴ P with m(X) = m(P) and X ∈ 𝒞(X). Then:
- X ∈ 𝒞(P);
- C_P(X) = Z(X);
- 𝒞(X) = 𝒞(P) ∩ [Z(X), X].

**Proof.**
- Membership and the centralizer: m(P) ≥ |X||C_P(X)| ≥ |X||Z(X)| = m(X) = m(P), so both inequalities are equalities.
- (⊇) Take A ∈ 𝒞(P) with Z(X) ≤ A ≤ X. Then C_X(A) = C_P(A), because C_P(A) ≤ C_P(Z(X)) = C_P(C_P(X)) = X, using that X is a member. So w_X(A) = m(P) = m(X).
- (⊆) Take A ∈ 𝒞(X). Then m(X) = |A||C_X(A)| ≤ |A||C_P(A)| ≤ m(P), so A ∈ 𝒞(P) and C_X(A) = C_P(A). Also Z(X) ≤ C_X(A) ≤ X, and C_X(A) ∈ 𝒞(X) by duality, so A = C_X(C_X(A)) ⊇ Z(X).

The claim applies to all six groups. GAP check: 178 instances of the interval lemma on groups of order 16 and 32, 0 failures.

## O3.3 Centralizer duality
**Claim.** For members A, B ∈ 𝒞(P): C(A ∩ B) = C(A)C(B). (Double centralizer plus the fact that 𝒞 is a sublattice. GAP: 10653 pairs, 0 failures.)

Consequences:
- S = UW and R = U ∩ W.
- C_P(H_v) = U·Z(G_v).

## O3.4 Elementary centres
**Claim.** R, U, W, S and Z(G_v) are all elementary abelian.

**Proof.**
- From O3.3 and the orders in O3.1: W = W_0·R with W_0 elementary, U = U_0·R likewise, and Z(G_v) = W^v·R. This order-counting step uses r = 2 and d = 1.
- Hence ℧1(Z(X)) = ℧1(R) = R² for every X ∈ {M, N, G_v}.
- The rule J(X) = ℧1(Z(X)) is uniform and characteristic. By F13, the minimum witness forces J trivial.
- So R is elementary, and therefore U, W, Z(G_v) and S = UW are elementary.

Dimensions: dim R = r0, dim U = dim W = r0 + 2, dim W^v = r0 + 1, dim S = r0 + 4.

## O3.5 Module dictionary
Since C_P(S) = D, the group Q = P/D acts faithfully on S.

For D ≤ A ≤ P:
- C_P(A) = S^{A/D};
- A ∈ 𝒞(P) iff |A/D| = [S : S^{A/D}];
- in general [S : S^{Ā}] ≥ |Ā|.

Fixed points:

| Ā | S^Ā |
|---|---|
| ⟨t⟩ | W |
| V | U |
| ⟨t, v⟩ | W^v |
| ⟨v⟩ | U·W^v |
| Q | R |

Action of the generators:
- V acts trivially on U, and t acts trivially on W.
- Each v − 1 has rank 1, with image ⟨z_v⟩ ≤ R and kernel U·W^v.
- Either all z_v are equal, or {z_v} = Z∖0 for a plane Z ≤ R.

## O3.6 Length theorem
- 𝒞(P) is modular and self-dual, with ℓ(C(A)) = L − ℓ(A).
- f induces 𝒞(M) ≅ 𝒞(N), which gives ℓ(M) = ℓ(N).
- [D, M] ∩ 𝒞 is an M3 (length 2), so [D, N] ∩ 𝒞 has length 2. Hence D⟨t²⟩ ∈ 𝒞(P) and rank(t² − 1 | S) = 1.
- Consequently, on U the element t has a single Jordan block of size 3 (plus trivial blocks):
  - (t − 1)U = ⟨β, ρ⟩ with β ∉ R;
  - (t − 1)²S = ⟨ρ⟩ ≤ R.
- Further: L = ℓ(D) + 4, K = D⟨t², V⟩ ∈ 𝒞(P), and |C(K)| = 2|R|.
- Conditional members: ⟨t²v⟩D and ⟨tv⟩D are members iff z_v = ρ.

## O3.7 Transport and the exhaustive split
Transported subgroups:
- D' = f⁻¹(D) ∈ 𝒞(M), with M/D' ≅ C4 and [D', M] the chain D' < B' < M.
- E = f(D) ∈ 𝒞(N), with N/E ≅ C2², [E, N] ≅ M3, and t² ∈ Φ(N) ≤ E.

The image DD'/D is a nontrivial subgroup of V that is not cyclic of order 4, which gives two cases:

- **Case I:** DD' = M, equivalently ED = N. Then M/(D ∩ D') ≅ C4 × C2² and S ∩ S' = U, where S' = Z(D') = f⁻¹(S).
- **Case II:** DD' = H_v for some v. Then B' = H_v, f(H_v) = D⟨t²⟩, and S ∩ S' = Z(H_v) = U·W^v.

Further constraints:
- Radical: Rad(N) ⊄ D, because [D, N] is a non-complemented chain. Also Rad(M) ≤ D and Rad(M) ⊄ D'.
- r6: if the three H_v were pairwise isomorphic, (M, D', D) would be a smaller witness. So in a minimum witness the H_v are **not** all isomorphic.

## Sub-branch O3.I.ab (Case I, D abelian): CLOSED
**Proof.**
1. D is abelian, so D = S is elementary by O3.4. D' ≅ D, so D' is elementary too.
2. DD' = M centralizes D ∩ D', so D ∩ D' ≤ U.
3. Orders: |D ∩ D'| = |D|²/|M| = |D|/4 = |U|. Hence D ∩ D' = U.
4. Then M/U ≅ D/U × D'/U is elementary, so its quotient M/D' is elementary. This contradicts M/D' ≅ C4. ∎

## Open sub-branches (exhaustive with the closed one)
1. **O3.I.na:** Case I with D nonabelian.
2. **O3.II.ab:** Case II with D abelian (so D = S elementary).
   - Partial results:
     - D' = U·W^v⟨y⟩ is elementary, and E = H_0⟨e⟩;
     - the involutions of M all lie in H_v ∪ D';
     - t²D contains |D|/2 involutions.
   - Counting maximal abelian subgroups of order |D| gives 7 in M and 7 in N, so this count gives no contradiction.
   - The remaining lever is the non-isomorphism of the H_v.
3. **O3.II.na:** Case II with D nonabelian.

Optional refinement for all three: dim Z = 1 vs dim Z = 2, and ρ ∈ Z or not. When Z is a plane and ρ ∈ Z, exactly one G_v is "odd". No intrinsic invariant exploiting this was found.

## GAP evidence
- Script: `o3_cdlemmas.g`, run on all nonabelian groups of order 16 and 32.
- Results: 178 interval-lemma instances (O3.2) and 10653 meet-duality pairs (O3.3), with 0 failures.
- An order-64 run exceeded the 9-minute limit and was dropped.

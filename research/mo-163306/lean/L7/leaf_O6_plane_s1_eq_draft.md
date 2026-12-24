# L7 — equal-weight plane, `leaf_O6_plane_s1_eq` (REVISER, consolidated)

**Status.** There is no whole-leaf proof. This document consolidates
the accepted L4b/L5/L6 closures and inserts the L6-review §4 repair,
so §1 can be adopted. It also proves `c ∈ R` on E4b-2 (§2, the L6
review §6.3 objection), which gives |P| ≥ 262144 there. Finally it
derives new structural constraints for E2b-II-small (§3). The residual
list is unchanged: E4b-2, E4c-nc, E2b-II-small, E2b-II-large, E2d-I,
E2d-II. The constraints on those cells are stronger.

Leaf (Skeleton.lean:22124):
`leaf_O6_plane_s1_eq (w : Witness P) (c : w.Branch 1 1) (hb : w.b = 2)
(indep : w.Independent) (h : O6.planeEqual w ∧ ¬ O6.sharedDirection w) : False`.

## 0. Notation and cell tree

Notation follows `L3/leaf_O6_draft.md` §§1, 8 and `L6/..._draft.md` "Setup".

- **Groups.** D = M∩N, with P/D = M/D × N/D ≅ C2² × C4. The five
  groups are M, N, G_1, G_2, G_3, all normal in P because P/D is abelian.
  They are pairwise kernel-isomorphic and none descends.
- **Top and bottom.** H_X and K_X are the CD top and bottom of X.
  A = H_D and E = Z(A) = K_D. H = H_N and B = K_N = Z(H). H_M and
  C = K_M. I = B∩C. H_i and B_i are the top and bottom of G_i.
- **Centres.** R = Ω1 Z(P), U = Ω1 Z(M), W = Ω1 Z(N).
- **Equal weight.** C_P(E) = A, C_P(B) = H, C_P(C) = H_M, E = BC,
  A = H_M∩H, and q = [H_M:A] = [H:A] = [B:I] = [C:I] ≥ 4. Also
  ℓ = [D:A].
- **Exterior lifts.** h_i acts on B by 1 + z_iλ_i, and
  Z = {1, z_1, z_2, z_3} is a central plane. "Shared direction i" means
  I ≤ B_i. Then H_M∩H_i = A⟨m_i⟩ covers A with colour z_i.
- **T, J and labels.** T_X = [K_X, X] and J_X = ⟨all CD cover labels of X⟩.
  The label of a CD cover F < J in X is ([J:F], [J, C_X(F)]). At index 2
  this label has order 2, the "colour". The label multiset is
  chain-independent.
- **Projection.** imageN = [HD:D] ∈ {2, 4}. Full means 4; middle means 2.

| cell | status | source |
|---|---|---|
| E4a, E2a | closed | L4b (accepted) |
| E2c, E2d-cyc, E4c-cyc (H/A cyclic) | closed | L5 Prop T1 |
| E2b-DH, E2d-DH (D ≤ H) | closed | L5 Prop T2 + L5-review §4 repair (y ∉ C_P(B)=H, so y odd) |
| E2b-I (one odd lift) | closed | L6 §§1–2 (Lemmas 1, 2), L6 review §3 |
| E4b, case 1 (c = z_1), E/B elementary | closed | L6 §5.1, L6 review §6.1 |
| E4b, E/B cyclic, both rows | closed | L6 §5.2, L6 review §6.2 |
| **E4b-2** (row 2, E/B and E/C elementary) | open; new: c ∈ R, \|P\| ≥ 262144 | §2 |
| **E4c-nc** | open; \|P\| ≥ 65536 | §1 |
| **E2b-II-small** (ℓ = 4) | open; new structure | §3 |
| **E2b-II-large** (ℓ ≥ 8) | open | §1 |
| **E2d-I, E2d-II** | open; q ≥ 8 | §1 |

The exhaustiveness of this tree is the one recorded in L5 §0 / L6 §7.
It is not changed here.

## 1. T_N > Z on the whole leaf, and the size bounds (L6 §§3–4 + repair)

**Repair sentence (L6 review §4), inserted into L6 §3.** Suppose
T_N = Z. A kernel isomorphism M ≃* N carries T_M = [C, M] to T_N = Z
and Z(M) to Z(N), so U goes to Ω1 Z(N). Hence T_M ≤ U is an elementary
plane. It is distinct from Z because T_M ≠ T_N; equal T would be a common
characteristic subgroup and give descent. The same isomorphism carries
J_M ∩ T_M to J_N ∩ Z, which is 1 by L6 §3 (proved there as written).
So J_M ∩ T_M = 1.

With this sentence, the three branches of L6 §3 go through as the review
checked:

- middle with t moving T_M;
- middle with t fixing T_M;
- full.

This gives:

**Proposition 1.1 (T_N > Z).** On the whole leaf, T_N ⊋ Z.

**Proposition 1.2 (size).** |P| = 16ℓ|A| and |P||R| ≤ |A||E|, so
|P| ≥ 256 ℓ² |R| [A:E] ≥ 1024 q² [A:E]. With Prop. 1.1 and L6 §4/§6 as
audited (L6 review §5), every residual cell has **|P| ≥ 65536**. The
bound |P| ≥ 32768 holds unconditionally on the leaf.

**Proposition 1.3 (L6 §6, review §5).** In E2b-II, an odd g ∈ N with
g² ∈ H and [I, g] = ⟨z_j⟩ creates a unique shared direction j. Hence
no such g exists when ℓ = 4, because ℓ = 4 has two shared directions.

## 2. E4b-2: c is central, |R| ≥ 16, |P| ≥ 262144

**Lemma 2.1 (normal cover labels are central).** Let X ⊴ P. Let F < J
be CD members of X with [J:F] = 2, and suppose F and J are both normal
in P. Then the colour c = [J, C_X(F)] lies in R.

*Proof.* The CD dual F* = C_X(F) is normal in P, because X and F are.
Hence [J, F*] ⊴ P. By the index-2 label fact (L3 §1), this commutator
group has order 2. A normal subgroup of order 2 in a p-group is central,
so c ∈ Ω1 Z(P) = R. ∎

GAP screen: `o6eq_labelcentral.g`, output in `o6eq_labelcentral.out`.
It runs over all non-abelian P of order 32 and 64, every non-abelian
maximal X, and all index-2 pairs F < J of CD members of X with both
normal in P. It checks that |[J, C_X(F)]| = 2 and that this group lies
in Z(P). Result: order 32, 978 pairs tested, 0 failures. The order-64
sweep hit the 10-minute run limit and was stopped, so it gave no result.
The lemma's proof is two lines and does not rely on the screen.

**Proposition 2.2 (c ∈ R on E4b-2).** Recall the setting (L6 §5,
accepted reduction).

- Full projection, q = 4, A non-abelian, H/A ≅ C4, H_M/A ≅ C2².
- Exactly one shared direction, direction 1.
- The upper chain of M is A < A⟨m_1⟩ < H_M, with colours z_1 then c,
  where c ∉ Z ∪ {δ} and d(c) = 1.
- The upper colours of N are δ, δ, with δ ∈ R − Z.

Then c ∈ R.

*Proof.* The CD lattice of M contains A < A⟨m_1⟩ < H_M with
A⟨m_1⟩ = H_M ∩ H_1, because direction 1 is shared.

- H_M is characteristic in M ⊴ P, so H_M ⊴ P.
- H_1 is characteristic in G_1 ⊴ P, so H_1 ⊴ P.
- Therefore A⟨m_1⟩ = H_M ∩ H_1 ⊴ P.

The chain is chain-independent, so the label of the cover
A⟨m_1⟩ < H_M is c. Lemma 2.1 applies with X = M, F = A⟨m_1⟩, J = H_M.

Explicitly, C_M(A⟨m_1⟩) = C_E(m_1) =: E_1, using C_M(A) = E. Then
[E_1, H_M] = [E_1, m_2]. This is the image of the homomorphism
e ↦ [e, m_2] on the abelian group E_1 (m_2 acts on E_1 with
m_2² ∈ A⟨m_1⟩ acting trivially). Its order is [E_1 : C_{E_1}(m_2)].
Now C_{E_1}(m_2) = C_E(H_M) = C and [E_1 : C] = 2, so the image is
⟨c⟩. The order is 2 and the group is normal, so c ∈ R. ∎

This answers the L6 review §6.3 objection. The objection was that E_1
had not been shown normal in P. It is the dual of H_M ∩ H_1, which is
normal.

**Corollary 2.3.** On E4b-2, |R| ≥ 16 and |P| ≥ 262144.

*Proof.* d(c) = 1, so c ∈ J_D = L ≤ J_N. Also δ ∈ J_N and c ≠ δ, so
⟨c, δ⟩ ≤ J_N ∩ R is a plane. By L6 §5 (accepted), J_N ∩ Z = 1, so
Z ∩ ⟨c, δ⟩ = 1. Hence Z⟨c, δ⟩ ≤ R has order 16. Then

|P| ≥ 256 ℓ² |R| [A:E] ≥ 256 · 16 · 16 · 4 = 262144,

using ℓ ≥ q = 4 and [A:E] ≥ 4, since A is non-abelian. ∎

**Corollary 2.4 (all four colours of E4b-2 are central).** z_1, c, δ ∈ R,
and Z ≤ R. The remaining witness constraints for E4b-2 are those in
L6 §5:

- every v ∈ B − IW has [v, D] ⊄ T_M;
- every v ∈ C − IU has [v, D] ⊄ T_N;
- F_* = [I, D] ⊇ Z and F_* ≤ T_M ∩ T_N.

L6 §5.3 is not used.

**Attempted closure (not achieved).** The L6 §5.1 argument closes row 1
by showing that the special C4-interval of colour z_1 in M gives
[B, D] = F_* ≤ T_M. In row 2 the special colour δ in N has no special
counterpart in M:

- z_1 and c each occur once among the M-increments;
- the D-copies of c are not tied to a C4-interval.

So the §5.1 transport is unavailable. A closure would need either:

- a second intrinsic invariant separating "δ repeated" from
  "z_1, c distinct", for example the number of central colours of odd
  half-count, which is now computable because all of them lie in R; or
- an explicit P.

Neither was completed.

## 3. E2b-II-small: structure (ℓ = q = 4, all lifts even, two shared directions)

Setting (L6 §§4, 6, accepted modulo §1):

- middle projection, q = 4, H/A ≅ C2², all lifts even;
- ℓ = 4;
- shared directions 1 and 2, with direction 3 not shared;
- [I : U] = 2, B_0 = U;
- T_N ≤ R and J_N ∩ Z = 1.

Let t ∈ N be odd, so N = D⟨t⟩, and take x, y with D = A⟨x, y⟩.

**3.1 Quotients.**

- N/H ≅ C2². The reason is t² ∈ H (L6 §4) and y² ∈ A⟨x⟩ ⊂ H.
- H is characteristic, and M ≃* N matches tops, so M/H_M ≅ N/H ≅ C2².
  Hence D/A ≅ C2², y² ∈ A, and H = A⟨x, t²⟩.
- H_M = A⟨m_1, m_2⟩ with m_i ∈ H_M ∩ H_i. A lift h_3 acts on C as y does,
  modulo H_M.

**3.2 The group [C, x].**

- [C, x] = [C, H ∩ D] ⊴ P. The reasons: C and H ∩ D = A⟨x⟩ are normal
  in P, A centralises C, and C is abelian, so [C, A⟨x⟩] = [C, x].
- [C, x] ⊆ T_M ≤ U. The setting has T_N ≤ R ≤ Z(N). A kernel isomorphism
  M ≃* N carries T_M to T_N and Z(M) to Z(N), so T_M ≤ Z(M). T_M is then
  elementary, because T_N is.
- Hence [C, x] ≅ C/C_C(x) is elementary of order 2 or 4. It is
  nontrivial because x ∉ H_M = C_P(C). Here I ≤ C_C(x), since x ∈ H
  centralises B, and C_C(x) ∩ C_C(t²) = C ∩ C_P(H) = C ∩ B = I.
  (Order exactly 4, i.e. C_C(x) = I, is **not** proved.)

**3.3 The bottom.** [I, D] = [I, y] = ⟨z_3⟩, since direction 3 is the
only unshared direction and x ∈ H centralises B ⊇ I. Also B ⊃ I ⊃ U = B_0
with B/U ≅ C2³, and I = ker λ_1 ∩ ker λ_2 inside B.

**3.4 Colours.**

- The upper N-interval [A, H] has its atoms among A⟨t²⟩ and A⟨t²x⟩.
  A⟨x⟩ is not a member, because its centraliser in E is B = H*, so A⟨x⟩
  is not closed.
- The colours are c_1 = [C, a] with a ∈ {t², t²x}, and c_2 = [k, x] ∈ [C, x] ⊆ T_M.
- In M, the upper interval [A, H_M] has exactly the two atoms A⟨m_1⟩ and
  A⟨m_2⟩. A⟨m_1m_2⟩ is not a member, because direction 3 is not shared.
- The M-colours are z_1, z_2. Both atoms H_M ∩ H_i are normal in P, so
  Lemma 2.1 confirms this centrality independently.

**3.5 Corollary of Lemma 2.1.** If an N-atom A⟨a⟩ is normal in P, then
c_1, c_2 ∈ R. This holds, for example, if A⟨a⟩ is the unique atom or is
the intersection H ∩ H_i for some i. Then the descent criterion below
reduces to a computation inside R.

**3.6 The descent criterion.**

- J_M = J_D Z and J_N = J_D ⟨c_1, c_2⟩, by the upper-increment formulas;
  the lower increments in E2b-II are D-colours by B_0 = U.
- Claim, not checked line by line: J_{G_i} = J_N⟨z_i⟩, because G_i
  shares N's bottom chain up to the direction-i twist.
- Given the claim, J_{G_i} T_{G_i} = J_N T_N for all i, because
  T_{G_i} = T_N and z_i ∈ Z ≤ T_N (Prop. 1.1).
- So if J_M T_M = J_N T_N, the subgroup J_N T_N is characteristic in
  all five groups, and descent follows.

I did not prove J_M T_M = J_N T_N, or even comparability. This is the
precise gap for E2b-II-small.

**Witness constraints (E2b-II-small)** for a construction attempt:

- |P| ≥ 65536;
- D/A ≅ C2²;
- [C, x] ⊴ P is elementary, nontrivial, inside U ∩ T_M;
- [I, D] = ⟨z_3⟩;
- the odd g ∈ N act on I by τ or τ + z_3λ_3, and neither image is a line of Z
  (Prop. 1.3).

## 4. Residual list (exact)

1. **E4b-2.** Full, q = 4, A non-abelian, E/B and E/C elementary, one
   shared direction, M-increments z_1, c and N-increments δ, δ, with
   c ∉ Z ∪ {δ}, d(c) = 1, J_N ∩ Z = 1. **New:** c ∈ R, |R| ≥ 16,
   |P| ≥ 262144.
2. **E4c-nc.** Full, q ≥ 8, H/A non-cyclic; |P| ≥ 65536.
3. **E2b-II-small.** ℓ = 4. **New:** the §3 structure, and the gap
   J_M T_M ≟ J_N T_N.
4. **E2b-II-large.** ℓ ≥ 8, all lifts even; |P| ≥ 65536 (≥ 262144 from
   the formula, since ℓ ≥ 8 and |R| ≥ 4).
5. **E2d-I.** Middle, q ≥ 8, H/A non-cyclic, D ≰ H, one odd lift.
6. **E2d-II.** As E2d-I, but with all lifts even.

Closed in this document: none as a whole cell. The new proved results
are Prop. 1.1–1.2 (repair inserted, now adoptable), Lemma 2.1, and
Prop. 2.2 with Cor. 2.3.

# L6 (b): leaf_O6_line_evenEven_s1_big — maths draft (uniform-proof direction)

**Status: NOT closed.**
- New: an isomorphism-invariant *intersection rule* J(G) (Lemma J). It makes A intrinsic on every line where all minimal CD members lie inside E.
- Consequences:
  - Lemma J2 rigidifies all mixed patterns.
  - Lemma S transports A, E, H, B, ⟨z_v⟩, ⟨a⟩ and T_N in imgEven.Sat*, which gives new equalities.
- Sub-cells closed this round: (i) imgEven with n_E(0)=3, n_out(0)=0 and some n_E(l)=2; (ii) imgEven lines with n_E=1 and three or more outside members when n_out(0)=0; (iii) the k-type part of the Sat* fixed-space count.
- No residual cell of L5 is closed as a whole. The exhaustive refinement is in §6.

Inputs: only reviewed material, namely L3 §§1, 2, 5, 6, L4b Lemmas 1–7 with their review, and L5 Lemma CD with the corrected n_E table of the L5 review. No item from the do-not-cite lists is used.

## 0. Notation (as in L3/L4b/L5)

- D = M∩N. A = H_D, E = K_D = Z(A), elementary abelian. (A,E) is a CD pair of D, N, M and every G_v, since all six maxima agree (L3 §5). Hence C_{G_v}(A) = E, C_{G_v}(E) = A, C_{G_v}(H) = B, C_{G_v}(B) = H, Z(H) = B.
- H = H_N = A⟨e⟩ with e = t², t odd, [t,P] ≤ A. H_M = A⟨h_0⟩.
- B = K_N = I⟨w⟩, C = K_M = I⟨k⟩, I = B∩C, E = BC.
- H_v = A⟨e,h_v⟩ and B_v = K_{G_v} = C_E(H_v), with |E:B_v| = 4; B_0 = I.
- P/A ≅ Y × C_2² × C_4 is abelian (L3 §6), with Y = D/A. Hence G_v/A = Y × ⟨h̄_v⟩ × ⟨t̄⟩ (for v=2 use h̄_2 = ȳh̄_0h̄_1).
- Additive notation on E. δ_x(ε) = [ε,x], and δ_{xy} = δ_x + δ_y + δ_y∘δ_x.
- z_v = [w,h_v], with Z = ⟨z_0,z_1,z_2⟩ ≤ F = [I,D] ≤ T_N = [B,N] = [I,N] ≤ B_* := I∩B_1∩B_2. a = [k,e] ≠ 0, c_l = [k,h_l] ∉ ⟨z_l⟩ (l = 1,2), g(n) = [k,n].
- [E,P] ≤ I, since P acts trivially on E/B and on E/C, both of order 2.
- n(G_v) = n_E(v) + n_out(v) (Lemma CD), where n(G_v) counts CD members of order 2|B_v|; it is isomorphism-invariant.
  - n_E(0) = 2 + [a ∈ ⟨z_0⟩].
  - n_E(l) = 1 + [c_l ∈ a+⟨z_l⟩].
- Rank-one elements: e always has rank 1 on E, since C_E(e) = B. A member B_v⟨x⟩ with x ∈ E corresponds to the unique rank-1 element g ∈ H_v/A killing x, and its dual is A⟨g⟩.

## 1. Lemma J (an intrinsic intersection rule)

For a group G whose CD lattice has least member K and greatest member T with C_G(K) = T, define

J(G) := ⋂ { C_G(X) : X a CD member of order 2|K| }   (J(G) := T if there are none).

J is defined from the CD lattice only, so φ(J(G)) = J(G′) for every isomorphism φ: G → G′.

**Lemma J.** On each line v:
1. If n_E(v) ≥ 2, then J(G_v) ≤ A, with equality iff n_out(v) = 0.
2. If n_E(v) = 1, then J(G_v) ≤ H, with equality iff n_out(v) = 0.

*Proof.*
- An inside member B_v⟨x⟩ (x ∈ E∖B_v) has dual C_{H_v}(x) = A⟨g⟩, where g is the rank-1 element of H_v/A killing x.
- Distinct inside members belong to distinct g: an x killed by two of e, h_v, h_ve is killed by all three, so x ∈ C_E(H_v) = B_v.
  - With n_E(v) ≥ 2, two distinct A⟨g_1⟩, A⟨g_2⟩ meet in A.
  - With n_E(v) = 1, the only rank-1 element is e (always rank 1), so the inside member is B and its dual is H.
- An outside member B_v⟨c⟩ (c ∉ E) has dual C_{H_v}(c). This dual does not contain A, since A ≤ C(c) would mean c ∈ C_{G_v}(A) = E.
- Hence the intersection drops strictly below A (resp. below H) as soon as n_out(v) > 0. ∎

**Lemma J2 (rigidity).** Suppose some line v has n_E(v) ≥ 2 and n_out(v) = 0. Put n := n(G_v) = n_E(v). Then for every line w:
- (a) If n_E(w) ≥ 2, then n_out(w) = 0 and n_E(w) = n.
- (b) If n_E(w) = 1, then n ∈ {2,3}, and n_out(w) = n−1 ∈ {1,2}. There is c ∈ H∖E with c² = 1 such that:
  - every outside member on w is B_w⟨c′⟩ with c′ ∈ cB;
  - A′ := C_H(c) has index 2 in H and A′ = J(G_w) = φ(A) for every isomorphism φ: G_v → G_w;
  - φ(E) = C_{G_w}(A′) = B⟨c⟩ is elementary abelian of order |E|;
  - G_w/A′ ≅ G_v/A is abelian, i.e. [G_w,G_w] ≤ A′.

*Proof.*
- By Lemma J, J(G_v) = A, and |J(G_w)| = |A| by invariance.
- (a) By Lemma J, J(G_w) ≤ A, with equality iff n_out(w) = 0. Equal orders force equality, so n_out(w) = 0, and then n = n_E(w).
- (b) J(G_w) = H ∩ ⋂_c C_{H_w}(c) = ⋂_c C_H(c) over the outside generators c, and |H : J(G_w)| = 2.
  - Outside generators lie in H: the cosets h_wA and h_weA act on E like h_w and h_we, which have rank 2 when n_E(w) = 1, whereas |E : C_E(c)| ≤ 2 for any generator c of a member of order 2|B_w|.
  - Since Z(H) = B ∌ c, each C_H(c) has index exactly 2 in H. All of them contain J(G_w), so they all equal A′ := J(G_w).
  - C_{G_w}(A′) contains B (central in H) and each c. It equals φ(E), of order |E| = 2|B|. Hence B⟨c⟩ = φ(E) for each c: all outside generators lie in a single coset cB, and φ(E) is elementary, so c² = 1.
  - Modulo B_w the coset cB gives at most two members, B_w⟨c⟩ and B_w⟨cx⟩ with x ∈ B∖B_w. So n_out(w) ≤ 2.
  - n_out(w) = 0 would give J(G_w) = H, of the wrong order.
  - G_w/A′ ≅ G_v/A, which is abelian. ∎

**Corollary J3.**
- In imgEven: if n_out(0) = 0, then every line l with n_E(l) = 2 has n_out(l) = 0 and n_E(l) = n_E(0). If such an l exists, n_E(0) = 2.
  - Hence n_E(0) = 3 with n_out(0) = 0 forces n_E(1) = n_E(2) = 1 and n_out(1) = n_out(2) = 2.
  - Conversely, if some line l has n_E(l) = 2 and n_out(l) = 0, then n_out(0) = 0 (apply J2(a) with v = l, w = 0).
- In imgMixed (n_E = (2,1,2) on lines (0,i,j)): either
  - n_out(0) = n_out(j) = 0 and n_out(i) = 1 (it cannot be 2, since n = 2), with the rigid structure of J2(b) on line i; or
  - n_out(0) = n_out(j) ≥ 1 and n_out(i) ≥ 2.

## 2. Lemma S (imgEven.Sat*: transport of the whole frame)

Assume imgEven.Sat*: n_out ≡ 0 and n_E ≡ 2. Then a ∉ ⟨z_0⟩, and c_l ∈ a + ⟨z_l⟩ for l = 1,2 (L5 Prop. 3.3), so a ∉ ⟨z_l⟩.

Normalise k by an element of I (L5 review), so that [k,y] = 0. Writing c_l = a + ε_l z_l, the rank-1 elements of H_v/A are:
- ē and h̄_0 on line 0, since C_E(h_0) = C and h_0e has rank 2;
- ē and h̄_lē on line l, since h_l has rank 2 because c_l ∉ ⟨z_l⟩.

Put h*_0 = h_0, h*_l = h_le, C*_0 = C and C*_l = C_E(h_le) = B_l⟨kw^{ε_l}⟩.

**Lemma S.** Every isomorphism φ: G_v → G_w satisfies:

φ(A) = A, φ(E) = E, φ(H) = H, φ(B) = B, φ(B_v) = B_w, φ(h*_vA) = h*_wA, φ(C*_v) = C*_w,

φ(⟨z_v⟩) = ⟨z_w⟩, φ(⟨a⟩) = ⟨a⟩, φ(T_N) = T_N.

*Proof.*
- A = J(G_v) by Lemma J, and E = C_{G_v}(A).
- In the abelian group G_v/A = Y×⟨h̄_v⟩×⟨t̄⟩, the squares form Y²⟨ē⟩ ≤ N/A. Hence H_v/A ∩ (G_v/A)² = ⟨ē⟩, because h_v ∉ N. So H is intrinsic.
- B = C_E(H). h*_v is the other rank-1 element of H_v/A, and C*_v = C_E(h*_v).
- ⟨z_v⟩ = [B,H_v] and ⟨a⟩ = [E,H].
- T_N = [B,G_v]: for b ∈ B and n ∈ N, [b,nh_v] = [b,n] + λ_v(b)z_v, because [b,n] ∈ T_N ≤ B_v. Moreover Z ≤ T_N. ∎

**Corollary S1.** [E,G_l] ⊆ B_l for l = 1,2. Hence Γ := [E,N] ≤ B_*: the characters λ_1, λ_2 vanish on a, u_0 := [k,t] and g(D).

*Proof.* [E,G_0] ≤ [E,P] ≤ I = B_0, and φ(B_0) = B_l by Lemma S. ∎

Consequently δ_{h_v} kills Γ, and so δ_{nh_v} = δ_n + δ_{h_v} on E for n ∈ N.

**Corollary S2 (rank multiset).** For each r, the number #{n ∈ N/A : dim(⟨z_v⟩ + [E,n]) = r} is the same for v = 0,1,2. In particular #{n ∈ N/A : z_v ∈ [E,n]} does not depend on v.

*Proof.*
- φ induces a bijection G_v/A → G_w/A preserving the rank of δ on E.
- The N/A part of each G_v/A is common, so the multiset of ranks over the coset (N/A)h̄_v is invariant.
- On line 0: im δ_{nh_0} = ⟨z_0⟩ + [E,n].
- On line l: im δ_{nh_l} = ⟨z_l⟩ + ⟨g(n)+a⟩ + [I,n] = ⟨z_l⟩ + [E,ne], since δ_e kills Γ ≤ I. Substitute n ↦ ne. ∎

**Corollary S3 (fixed spaces).** Let I_z := {x ∈ I : [x,N] ≤ ⟨z⟩}. Then |I_{z_0}| = |I_{z_1}| = |I_{z_2}|.

*Proof.*
- S_v := {b ∈ E : [b,G_v] ≤ ⟨z_v⟩} is intrinsic by Lemma S.
- Line 0: [b,h_0] ∈ ⟨z_0⟩ always, so S_0 = {b : [b,N] ≤ ⟨z_0⟩}. This contains no b ∈ kB, since [kb,e] = a ∉ ⟨z_0⟩. Hence S_0 = I_{z_0} ⊕ ⟨w⟩.
- Line l: [x+βw+κk, h_l] = (λ_l(x)+β)z_l + κc_l ∈ ⟨z_l⟩ iff κ = 0. Hence S_l = I_{z_l} ⊕ ⟨w⟩. ∎

Similarly, with ⟨a⟩ = [E,H]: |V_a ∩ C| = |V_a ∩ C*_1| = |V_a ∩ C*_2|, where V_a = {b : [b,N] ≤ ⟨a⟩}.

**What Sat\* still lacks.**
- These equalities are symmetric in v and gave no contradiction by hand.
- The kernels give no handle: by L3 §6, neither A nor E is given by a kernel rule (f(A) ≠ A), so the descent lemma cannot use J.
- The natural overgroup-intrinsic candidates for J that might also be kernel-transportable are R, ⟨a⟩, T_N and Γ. Each would need a kernel isomorphism f with f(J) = J, and none is available.
- Residual Sat\* is therefore the following module statement:
  - there are isomorphisms φ_l: G_0 → G_l with all the transports of Lemma S;
  - φ_l(N/H) = {n·h_l^{ψ(n)}} for some character ψ of N/H (necessarily, since φ fixes H and maps h_0 to h_le);
  - the constraints S1–S3 hold;
  - g(Y) ⊄ T_N.

## 3. imgMixed.extraMember: refinement by J2

- **(M-a)** n_out(0) = n_out(j) = 0 and n_out(i) = 1. Rigid structure on line i, with a single involution c ∈ H∖E and A′ = C_H(c):
  - every isomorphism G_0 → G_i maps A ↦ A′ and E ↦ B⟨c⟩;
  - [G_i,G_i] ≤ A′, so c centralises [G_i,G_i] ⊇ [E,G_i] + [D,D] + [h_i,D] + [t,D];
  - G_i/A′ ≅ Y×C_2×C_4.
- **(M-b)** n_out(0) = n_out(j) ≥ 1 and n_out(i) ≥ 2. Here J(G_0) < A.

Neither cell is closed.

**Further proved structure in (M-a).** Let φ: G_0 → G_i be any isomorphism. Y is elementary (L4b), so (G_v/A)² = ⟨ē⟩ and G_i² ≤ H.

1. **φ(H) = H.** We have φ(H) = G_i²A′ ≤ H, and the orders are equal. Hence also φ(B) = C_{B⟨c⟩}(H) = B.
2. **Members.** The members of order 2|B_v| are {B, C} on line 0 and {B, B_i⟨c⟩} on line i. Hence φ(C) = B_i⟨c⟩, φ(I) = B_i and φ(H_M) = X′ := C_{H_i}(c).
3. **[c,G_i] ≤ B_i.** Transport [E,G_0] ≤ I = B_0 to get [B⟨c⟩,G_i] ≤ B_i.
4. **H_i/A′.** H_i∖H = h′A′ ∪ h′xA′, where h′ ∈ X′∖H (so [h′,c] = 1) and x ∈ H∖A′, with φ(h_0A) = h′A′ and φ(h_0eA) = h′xA′.
5. **Involution count on line j.** On line j, J = A as well and the same argument applies. There φ(h_0A) = h_jeA (the rank-1 coset, since c_j = a), and so φ(h_0eA) = h_jA. By F1, h_jA has no involution, hence neither has h_0eA.
6. **Involution on line i.** On line i, h′xA′ therefore has no involution. The involution in h_iA (L4b) thus lies in X′∖H, and so commutes with c.

Sub-cases:
- c ∈ A∖E: then E ≤ A′.
- c ∈ eA: then C_E(c) = B, and [k,c] = a must lie in B_i (true, a ∈ R).

I found no contradiction in either sub-case.

## 4. imgEven.nonSat: refinement by J3

The pattern (n_E(0), n_E(1), n_E(2)) ∈ {2,3}×{1,2}×{1,2} splits as follows.

- **(N0)** n_out(0) = 0. By J2/J3, n = n_E(0) and:
  - (N0.1) n = 2 with at least one n_E(l) = 1. Each such line has exactly one outside member and the rigid J2(b) structure. Lines with n_E(l) = 2 are Sat.
  - (N0.2) n = 3, i.e. a = z_0, with n_E(1) = n_E(2) = 1 and n_out(1) = n_out(2) = 2. On each line both outside members lie in B_l⟨c_l^*, c_l^*x⟩ with one coset c_l^*B.
    - Extra proved fact: here [E,H_0] = ⟨z_0⟩ has order 2, since e, h_0 and h_0e all have image ⟨z_0⟩.
    - Transporting along φ: G_0 → G_l gives |[B⟨c⟩,H_l]| = 2, so [c,x] = z_l for every x ∈ H∖C_H(c).
  - **CLOSED:** n_out(0) = 0 together with n_E(0) = 3 and some n_E(l) = 2 (J2(a) gives n_E(l) = 3, impossible). Also CLOSED: any line with n_E = 1 carrying three or more outside members while n_out(0) = 0.
- **(N1)** n_out(0) ≥ 1. Then every line with n_E = 2 has n_out ≥ 1 (contrapositive of J2), and J(G_0) < A.

## 5. Checks

- `o6big_b_lemmaJ.g` (GAP; run in under 1 min) screens Lemma J on the L3 `s1` and `s2` controls. These are not witnesses and have [D:A] = 2, but they satisfy the line package.
  - It enumerates all CD members of order 2|B_v| and computes J(G_v).
  - It asserts J ≤ A (resp. J ≤ H), the equality criterion, and that all outside generators lie in H when n_E = 1. All assertions passed.
  - Output: s1 has (n_E,n_out) = (2,4), (1,1), (2,4) with |J| = 256, 1024, 256 and |A| = 1024. s2 has (2,4), (1,1), (1,1) with |J| = 128, 512, 512 and |A| = 512.
  - Note that the lines with n_E = 1 have exactly one outside member and |J| = |A|, i.e. the J2(b) shape occurs naturally. The n_E patterns agree with the L5 review.
- All other new statements are abstract consequences of Lemma CD (GAP-screened in L5: 332 groups, 0 failures) and the reviewed n_E table.
- Lemma J and J2 use only:
  - CD duality;
  - C_{G_v}(A) = E;
  - Z(H) = B;
  - rank 2 of h_w and h_we when n_E(w) = 1;
  - the invariance of orders.
- Lemma S additionally uses P/A ≅ Y×C_2²×C_4 (L3 §6, reviewed).

## 6. Residual sub-branches (exhaustive refinement of the L5 residual cells)

| cell | status |
|---|---|
| imgMixed.extra (M-a): n_out = (0,1,0) on (0,i,j); unique outside involution class cB on i, A ↦ C_H(c), E ↦ B⟨c⟩, [G_i,G_i] ≤ C_H(c) | OPEN |
| imgMixed.extra (M-b): n_out(0) = n_out(j) ≥ 1, n_out(i) ≥ 2 | OPEN |
| imgEven.Sat*: full frame transported (Lemma S), S1: Γ ≤ B_*, S2: rank multiset, S3: \|I_{z_v}\| constant | OPEN |
| imgEven.nonSat (N0.1): n = 2, n_out(0) = 0, lines with n_E = 1 have exactly one outside member, rigid as in J2(b) | OPEN |
| imgEven.nonSat (N0.2): a = z_0, n_E = (3,1,1), n_out = (0,2,2) | OPEN |
| imgEven.nonSat: n_out(0) = 0, n_E(0) = 3, some n_E(l) = 2 | **CLOSED** (J2a) |
| imgEven.nonSat: n_out(0) = 0, some n_E(l) = 1 line with n_out(l) ≥ 3 | **CLOSED** (J2b) |
| imgEven.nonSat (N1): n_out(0) ≥ 1; then n_out ≥ 1 on every n_E = 2 line | OPEN |

**YES-side constraints** for a would-be witness in this leaf:
- either some line has a minimal CD member generated outside E with the rigid J2(b) structure;
- or (Sat*) A is intrinsic in all G_v, and every overgroup isomorphism preserves the full frame (A, E, H, B, ⟨a⟩, T_N), while the kernel isomorphisms move A.

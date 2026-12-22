# C1 (generator / construct): twisted cycles of the functors F_T suffice. A reduction and a search

## Notation

All groups are finite. For a group K and a finite abelian group T, set

    F_T(K) := Hom(T, Z(K)) ⋊ Aut(K),

where δ ∈ Aut K acts on γ ∈ Hom(T, Z(K)) by γ ↦ δ∘γ. This is well defined because Z(K) is characteristic, so δ restricts to Z(K). The multiplication is (γ,δ)(γ',δ') = (γ·(δ∘γ'), δδ').

- F_1(K) = Aut K.
- e(K) := exp Z(K).
- For a finite abelian T, write T/eT = T ⊗ Z/e.

**Definition (twisted cycle).** Let n ≥ 2. A *twisted n-cycle* is a sequence (K_0, …, K_{n-1}; T_0, …, T_{n-1}) with indices mod n, such that

- K_{i+1} ≅ F_{T_i}(K_i) for all i, and
- K_1 ≇ K_0.

Put e_i := e(K_i) and E := lcm(e_0, …, e_{n-1}). The cycle is called

- **compatible** if T_i ⊗ Z/d_ij ≅ T_j ⊗ Z/d_ij for all i, j, where d_ij := gcd(e_i, e_j);
- **realisable** if it is compatible and one of the following holds:
  - E is odd;
  - every T_i ⊗ Z/e_i is trivial;
  - E is even and the glued group T* of Lemma 2 has all of its invariant factors (in T* ⊗ Z/E) even.

## Claim

**Theorem C1 (twisted-cycle reduction).**

(i) Every realisable twisted n-cycle yields a witness. Choose distinct primes p_1 < … < p_s and set N = p_1⋯p_s with:

- each p_j > max(E, |K_0|, …, |K_{n-1}|, 3);
- p_i ∤ p_j − 1 for all i ≠ j;
- gcd(p_j − 1, E) = t_j, where t_1 | … | t_s are the invariant factors of T* ⊗ Z/E.

Such primes exist by Dirichlet's theorem (Lemma 4). Then

    G := Hol(C_N) × K_0

satisfies Aut(G) ≇ G and Aut^n(G) ≅ G. More precisely, Aut^j(G) ≅ Hol(C_N) × K_j for every j ≥ 0.

(ii) Conversely, every finite G with Aut G ≇ G and Aut^n G ≅ G gives the twisted cycle K_i = Aut^i G with all T_i = 1, which is trivially realisable. So the MO 27861 question is **equivalent** to: *does a realisable twisted cycle exist?*

(iii) This is a strictly larger search space than plain Aut-cycles: each step may use a different twist T_i, and only T_i ⊗ Z/e_i matters. The special case n = 2 is the **twisted 2-cycle condition**

    F_A(F_B(K)) ≅ K,   L := F_B(K) ≇ K,   A ⊗ Z/d ≅ B ⊗ Z/d  (d = gcd(e(K), e(L))),

together with condition (R). If e(K) and e(L) are coprime, A and B are independent of each other.

(iv) **Computational part.** Two exhaustive GAP searches were run.

- *Part A.* There is no twisted cycle of any length n ≥ 2, with any twists and without assuming (C) or (R), whose members all have order ≤ 511.
- *Part B.* There is no twisted 2-cycle K → L → K with |K| ≤ 200 and |L| ≤ 2000, again without assuming (C) or (R).

Consequence: **no witness of the form H × K_0 exists** in either of the following cases, where H is complete, H^ab is arbitrary, and H shares no direct factor with any K_i:

- every Aut-image has the form H × K_i with |K_i| ≤ 511 (any period);
- the period is 2 and |K_0| ≤ 200, |K_1| ≤ 2000.

(See "Relevance" for the exact scope.)

## Proof

### Lemma 1 (only T ⊗ Z/e matters)

Let e = e(K).

- Every homomorphism T → Z(K) kills eT. So restriction gives a bijection Hom(T, Z(K)) = Hom(T/eT, Z(K)).
- This bijection is a group isomorphism, and it commutes with post-composition by δ ∈ Aut K.

Hence F_T(K) ≅ F_{T'}(K) whenever T/eT ≅ T'/eT', via the map (γ,δ) ↦ (γ',δ). The same reasoning gives:

- for T = ⊕ C_{t_k}, Hom(T, Z) ≅ ⊕_k Ω_{t_k}(Z), where Ω_m(Z) = {z : z^m = 1}, and Aut K acts diagonally;
- |Hom(⊕C_{a_k}, ⊕C_{b_l})| = ∏_{k,l} gcd(a_k, b_l).

The search code `C1_lib.g:TwFMap` builds exactly this group ⊕ Ω_{t_k}(Z(K)) ⋊ Aut K, as a subgroup of Z(K)^r ⋊ Aut K.

### Lemma 2 (gluing)

Assume (C) holds. For each prime r | E, choose an index i(r) that maximises v_r(e_i). Let T*_r be the r-part of T_{i(r)} ⊗ Z/r^{v_r(E)}, and let T* := ⊕_r T*_r. Then T* ⊗ Z/e_i ≅ T_i ⊗ Z/e_i for every i.

*Proof.* Both sides are finite abelian groups of exponent dividing e_i, so it suffices to compare r-parts.

- The r-part of T* ⊗ Z/e_i is T*_r ⊗ Z/r^{v_r(e_i)} = T_{i(r)} ⊗ Z/r^{v_r(e_i)}, because v_r(e_i) ≤ v_r(E).
- By (C), with d = gcd(e_i, e_{i(r)}) and v_r(d) = v_r(e_i), we have T_{i(r)} ⊗ Z/d ≅ T_i ⊗ Z/d.
- Tensoring further with Z/r^{v_r(e_i)} gives T_{i(r)} ⊗ Z/r^{v_r(e_i)} ≅ the r-part of T_i ⊗ Z/e_i. ∎

Conversely, any such T* forces (C), since both sides of (C) equal T* ⊗ Z/d_ij.

### Lemma 3 (the complete group Hol(C_N))

Let N = p_1⋯p_s be odd and squarefree, with p_i ∤ p_j − 1 for all i ≠ j. Let H := Hol(C_N) = C_N ⋊ U, where U := Aut(C_N) = (Z/N)^× acts by multiplication. Then:

- (a) H is complete;
- (b) H^ab ≅ U ≅ ∏_j C_{p_j − 1};
- (c) every nontrivial normal subgroup D of H has order divisible by some p_j.

*Proof.* Write C := C_N.

1. **C_H(C) = C.** The action of U on C is faithful, so U ∩ C_H(C) = 1, and C ≤ C_H(C) because C is abelian. Hence C_H(C) = C·(U ∩ C_H(C)) = C (Dedekind's modular law).
2. **Z(H) = 1.** Z(H) ≤ C_H(C) = C. The element 2 ∈ U (N is odd) acts by x ↦ x², which fixes only x = 1.
3. **C is characteristic.** gcd(|C|, |U|) = gcd(N, ∏(p_j − 1)) = 1 by hypothesis, so C is a normal Hall subgroup, and hence characteristic.
4. **Every automorphism is inner.** Let φ ∈ Aut H. Then φ(U) is a complement to C.
   - By the Schur–Zassenhaus theorem (Robinson, *A Course in the Theory of Groups*, 9.1.2; C is abelian so the conjugacy part needs no solvability assumption), φ(U) = U^h for some h ∈ H. Replace φ by inn_h^{-1}∘φ, so that φ(U) = U.
   - φ|_C ∈ Aut(C) = U is conjugation by some u_0 ∈ U. Replace φ by inn_{u_0}^{-1}∘φ, so that φ|_C = id and still φ(U) = U.
   - For u ∈ U and x ∈ C: u x u^{-1} = φ(u x u^{-1}) = φ(u) x φ(u)^{-1}. So u^{-1}φ(u) ∈ C_H(C) ∩ U = C ∩ U = 1.
   - Hence φ = id. So Aut H = Inn H ≅ H, which proves (a).
5. **Abelianisation.** For x ∈ C, [x, 2] = x^{-1}x² = x, so C ≤ H'. Since H/C ≅ U is abelian, H' = C and H^ab ≅ U. By the CRT, U ≅ ∏_j (Z/p_j)^× ≅ ∏_j C_{p_j − 1}. This proves (b).
6. **Normal subgroups.** Let D ⊴ H with D ∩ C = 1. Then [D, C] ≤ D ∩ C = 1, so D ≤ C_H(C) = C, giving D = 1. So a nontrivial D meets C nontrivially, and |D| is divisible by some p_j. This proves (c). ∎

(Completeness of Hol(C_N) holds for all odd N (Miller); only the case above is needed. `C1_check1` confirms it for N ∈ {3, 5, 7, 11, 13, 15, 33, 35, 51, 65, 77} and also for 21, 39, 55, where the coprimality hypothesis fails.)

### Lemma 4 (realising the glued twist)

Let E ≥ 1 and t_1 | … | t_s | E. Assume E is odd, or all t_j are even. Then for any bound M there exist primes M < p_1 < … < p_s with:

- gcd(p_j − 1, E) = t_j;
- p_i ∤ p_j − 1 for all i ≠ j.

Consequently U(N) ⊗ Z/E ≅ ⊕ C_{t_j}, where N = ∏ p_j.

*Proof.* Let R = rad(E). Construct p_j inductively. Write p_j − 1 = t_j·m and choose m's residue modulo R as follows, for each prime r | E:

- If v_r(t_j) < v_r(E), require r ∤ m. Then v_r(p_j − 1) = v_r(t_j) exactly.
- If v_r(t_j) = v_r(E), there is no condition, since already v_r(p_j − 1) ≥ v_r(E).

In both cases min(v_r(p_j − 1), v_r(E)) = v_r(t_j), so gcd(p_j − 1, E) = t_j.

To apply Dirichlet's theorem, the residue a := 1 + t_j·u modulo t_j·R must be a unit. That is, for every r | R with r ∤ t_j we also need r ∤ 1 + t_j·u. Such an r has v_r(t_j) = 0 < v_r(E), so u must avoid both 0 and −t_j^{-1} modulo r. This is possible for r ≥ 3. For r = 2 it is impossible, but r = 2 ∤ t_j with 2 | E is excluded by the hypothesis. Fix such u by the CRT.

Add the congruences p_j ≡ 2 (mod p_i) for each i < j. These moduli are coprime to t_j·R because p_i > E. Dirichlet's theorem then gives a prime p_j > max(M, p_{j−1}) in the resulting residue class modulo t_j·R·∏_{i<j} p_i. Then:

- p_i ∤ p_j − 1 for i < j;
- p_j ∤ p_i − 1 for i < j, since p_j > p_i.

Finally, U(N) ⊗ Z/E ≅ ⊕_j C_{p_j−1} ⊗ Z/E ≅ ⊕_j C_{gcd(p_j−1, E)} = ⊕ C_{t_j}. ∎

### Lemma 5 (Aut of a complete group times K; Bidwell–Curran–McCaughan)

Let H be complete, and suppose H and K have no common nontrivial direct factor. Then

    Aut(H × K) ≅ H × F_{H^ab}(K).

*Proof.* Bidwell, Curran and McCaughan (*Automorphisms of direct products of finite groups*, Arch. Math. 86 (2006) 481–489, Thm 3.2) prove the following. Under the no-common-direct-factor hypothesis, every automorphism of H × K has the form

    (h, k) ↦ (α(h)β(k), γ(h)δ(k)),

with α ∈ Aut H, δ ∈ Aut K, β ∈ Hom(K, Z(H)) and γ ∈ Hom(H, Z(K)), and every such quadruple gives an automorphism. Here Z(H) = 1, so β = 1.

Composition of (α,γ,δ) after (α',γ',δ') sends (h,k) to

    (αα'(h), γ(α'(h))·δ(γ'(h))·δδ'(k)),

so the product is

    (α,γ,δ)(α',γ',δ') = (αα', (γ∘α')·(δ∘γ'), δδ').

Consider the two subgroups

- Q := {(α,1,1)} ≅ Aut H ≅ H, and
- F := {(1,γ,δ)}.

F is the kernel of the projection to α, so it is normal. Multiplication in F is (γ,δ)(γ',δ') = (γ·δ∘γ', δδ'), so F ≅ Hom(H, Z(K)) ⋊ Aut K = Hom(H^ab, Z(K)) ⋊ Aut K = F_{H^ab}(K).

Every α is inner, and γ factors through H^ab, so γ∘α^{-1} = γ. Hence conjugation by (α,1,1) sends (1,γ,δ) to (1, γ∘α^{-1}, δ) = (1,γ,δ). So Q centralises F, Q ∩ F = 1 and QF is everything. Therefore Aut(H×K) = Q × F ≅ H × F_{H^ab}(K). ∎

`C1_check1 (b)` confirms this lemma with `IsomorphismGroups` for H = Hol(C_15), with T = C_2 × C_4 and K ∈ {(4,1), (4,2), (6,2), (8,3), (8,4), (12,2), (16,3)}. It also checks H = Hol(C_35) where the time limit allowed (see the outputs).

### Lemma 6 (cancellation)

For finite groups, H × A ≅ H × B implies A ≅ B. This follows from the Remak–Krull–Schmidt theorem (Robinson 3.3.8).

### Proof of Theorem C1

**Part (i).** Fix the primes from Lemma 4 with M := max(E, |K_i|, 3), and let H := Hol(C_N). By Lemma 3, H is complete and H^ab ≅ U(N), so H^ab ⊗ Z/E ≅ T* ⊗ Z/E. Hence, by Lemma 2, for every i:

    H^ab ⊗ Z/e_i ≅ T* ⊗ Z/e_i ≅ T_i ⊗ Z/e_i.

The remaining case, every T_i ⊗ Z/e_i trivial, is a plain cycle, and there one takes H = 1. Now:

- By Lemma 3(c), every nontrivial direct factor of H has order divisible by some p_j > |K_i|. So H and K_i have no common direct factor.
- By Lemma 5 and Lemma 1, Aut(H × K_i) ≅ H × F_{H^ab}(K_i) ≅ H × F_{T_i}(K_i) ≅ H × K_{i+1}.

By induction, Aut^j(G) ≅ H × K_{j mod n}. In particular Aut^n(G) ≅ H × K_0 = G, while Aut(G) ≅ H × K_1 ≇ H × K_0 by Lemma 6. ∎

**Part (ii)** is immediate: take T_i = 1.

**Part (iii)** is the case n = 2 of (i).

**Part (iv)** is the computation below. Pruning lemma used by the search:

**Lemma 7.** In any twisted cycle:

- (a) every K_i has Z(K_i) ≠ 1;
- (b) |Aut K_i| ≤ |K_{i+1}|;
- (c) |Hom(T_i, Z(K_i))| = |K_{i+1}| / |Aut K_i|.

*Proof.* Parts (b) and (c) are immediate from |F_T(K)| = |Hom(T, Z(K))|·|Aut K|.

For (a), suppose Z(K_i) = 1. Then F_{T_i}(K_i) = Aut K_i. For a centreless group X:

- X ≅ Inn X ⊴ Aut X;
- C_{Aut X}(Inn X) = 1, because φ inn_x φ^{-1} = inn_{φ(x)};
- hence Z(Aut X) = 1 and |Aut X| ≥ |X|.

So K_{i+1}, K_{i+2}, … are centreless with non-decreasing orders. Going once around the cycle forces all these orders to be equal. Then each Aut K_j = Inn K_j, so K_{j+1} ≅ K_j for all j, contradicting K_1 ≇ K_0. ∎

Hence the members of a twisted cycle with all |K_i| ≤ 511 lie in the set V_A of groups of order ≤ 511 with Z ≠ 1 and |Aut| ≤ 511. Every edge K → F_T(K) that stays inside order ≤ 511 is enumerated by running over the classes T/eT with |Hom(T, Z(K))| ≤ 511 / |Aut K| (by Lemma 1, finitely many).

For Part B, Lemma 7 gives |Inn L| divides |Aut L|, which divides |K|. The search also uses the following rigorous bound to skip computing Aut L.

**Lemma 8 (cheap lower bound).**

    |Aut L| ≥ |Inn L| · |Hom(L/L'Z(L), Z(L))| / |Z_2(L)/Z(L)|.

*Proof.* For f ∈ Hom(L/L'Z(L), Z(L)), define σ_f(x) := x f(x).

- σ_f is an endomorphism because f is central-valued.
- It is injective: x f(x) = 1 forces x ∈ Z(L), and then f(x) = 1, so x = 1.
- σ_f σ_g = σ_{fg}, because g(x) ∈ Z(L) is killed by f.

So these maps form a subgroup C ≅ Hom(L/L'Z, Z) of Aut L. If inn_y ∈ C, then [y, x] ∈ Z(L) for all x, so y ∈ Z_2(L). Hence |Inn L ∩ C| ≤ |Z_2/Z|, and |Aut L| ≥ |Inn L · C| ≥ |Inn L|·|C| / |Z_2/Z|. ∎

**Lemma 9 (prefilter before building L).** Let L = F_B(K), and let Z(K)^{Aut K} be the subgroup of Aut K-fixed points of Z(K). Then

    |Z(L)| ≤ |Hom(B, Z(K)^{Aut K})| · |Z(Aut K)|.

Hence a twisted 2-cycle requires |L| ≤ |K| · |Hom(B, Z(K)^{Aut K})| · |Z(Aut K)|.

*Proof.* Suppose (γ, δ) ∈ Z(L).

- Commuting with every (1, δ') gives δ ∈ Z(Aut K) and δ'∘γ = γ for all δ' ∈ Aut K. So γ takes values in Z(K)^{Aut K}.
- (γ, δ) ↦ (γ, δ) is therefore an injection Z(L) → Hom(B, Z(K)^{Aut K}) × Z(Aut K).

For the second statement: |L| / |Z(L)| = |Inn L| ≤ |Aut L| ≤ |K|, because K ≅ F_A(L) ⊇ Aut L. ∎

## Computational checks

All runs used GAP 4.16.1 under `timeout -s KILL`. All files are in this directory (`aletheia\g10`).

### C1_check1.g → C1_check1_out.txt (lemma verification)

RESULTS_CHECK1

### Search (Parts A and B)

The search consists of:

- `C1_prep.py`, which builds the node lists `C1_lista.g` and `C1_listb.g` from the existing |Aut| tables in `search/out/ag_*.txt`. These tables are complete for every order ≤ 511 (checked by the script).
- `C1_search.g` (Part A) and `C1_search2.g` (Part B, which adds the Lemma 8 prefilter).
- `C1_launch.py`, a restartable parallel driver with outputs in `C1_check2_out_{A,B}_*.txt`.
- `C1_analyze.py`, which writes the report to `C1_check2_report.txt`.

**Part A.**

- Vertex set: V_A = all non-cyclic groups of order ≤ 511 with Z ≠ 1 and |Aut| ≤ 511 (1534 groups), plus all cyclic C_m with 2 ≤ m ≤ 511.
- For each K ∈ V_A and each twist class T/eT with |Hom(T, Z(K))|·|Aut K| ≤ 511, the search builds F_T(K) and records its IdGroup.
- Tarjan's SCC algorithm is then run on the resulting digraph.

A twisted cycle with all |K_i| ≤ 511 would be a closed walk visiting at least two distinct isomorphism types, and hence an SCC with ≥ 2 vertices.

**Part B.**

- For each K with |K| ≤ 200, Z(K) ≠ 1 and |Aut K| ≤ 2000, and each class B with |F_B(K)| ≤ 2000, set L := F_B(K). This covers 2670 non-cyclic groups from `C1_listb.g`, plus every cyclic C_m with 2 ≤ m ≤ 200.
- Skip L unless all of the following hold: Z(L) ≠ 1, |Inn L| divides |K|, and the Lemma 8 bound is ≤ |K|.
- Otherwise compute Aut L, require |Aut L| to divide |K|, and test every class A with |Hom(A, Z(L))| = |K| / |Aut L| for IdGroup(F_A(L)) = IdGroup(K).

RESULTS_SEARCH

## Relevance

RESULTS_RELEVANCE

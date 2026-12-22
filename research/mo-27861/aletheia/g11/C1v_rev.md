# C1 (revised): twisted cycles of the functors F_T are equivalent to MO 27861, and none exists in the searched range

Revision of `g10/C1_gen.md` after the verifier's report `g11/C1v_ver1.md` (verdict: fixable).
All findings of the report are addressed; see "Changes from C1_gen.md" at the end.

## Notation

All groups are finite. For a group K and a finite abelian group T, set

    F_T(K) := Hom(T, Z(K)) ⋊ Aut(K),

where δ ∈ Aut K acts on γ ∈ Hom(T, Z(K)) by γ ↦ δ∘γ. This is well defined because Z(K) is characteristic, so δ restricts to Z(K). The multiplication is (γ,δ)(γ',δ') = (γ·(δ∘γ'), δδ').

- F_1(K) = Aut K.
- e(K) := exp Z(K); p(K) := the largest prime dividing |Z(K)| (p(K) := 1 if Z(K) = 1).
- For a finite abelian T, write T/eT = T ⊗ Z/e.

**Definition (twisted cycle).** Let n ≥ 2. A *twisted n-cycle* is a sequence (K_0, …, K_{n-1}; T_0, …, T_{n-1}), indices mod n, with

- K_{i+1} ≅ F_{T_i}(K_i) for all i, and
- K_1 ≇ K_0.

Put e_i := e(K_i) and E := lcm(e_0, …, e_{n-1}). The cycle is

- **compatible** (C) if T_i ⊗ Z/d_ij ≅ T_j ⊗ Z/d_ij for all i, j, where d_ij := gcd(e_i, e_j);
- **realisable** if it is compatible and (R) holds: E is odd; or every T_i ⊗ Z/e_i is trivial; or E is even and the glued group T* of Lemma 2 has all invariant factors of T* ⊗ Z/E even.

By Lemmas 1–2, a compatible twisted cycle is the same thing as a cycle with **one** fixed twist: K_{i+1} ≅ F_{T*}(K_i) for all i (an "F_{T*}-cycle").

## Claim

**Theorem C1 (twisted-cycle reduction).**

(i) Every realisable twisted n-cycle yields a witness. If every T_i ⊗ Z/e_i is trivial, put N = 1 (s = 0). Otherwise let t_1 | … | t_s be the invariant factors of T* ⊗ Z/E and choose primes p_1 < … < p_s, N = p_1⋯p_s, with

- p_1 > max(E, |K_0|, …, |K_{n-1}|, 3);
- p_i ∤ p_j − 1 for all i ≠ j;
- gcd(p_j − 1, E) = t_j.

Such primes exist by Dirichlet's theorem (Lemma 4). Then G := Hol(C_N) × K_0 satisfies Aut(G) ≇ G and Aut^n(G) ≅ G; more precisely Aut^j(G) ≅ Hol(C_N) × K_{j mod n} for every j ≥ 0.

(ii) Conversely, every finite G with Aut G ≇ G and Aut^n G ≅ G gives the twisted cycle K_i = Aut^i G with all T_i = 1, which is trivially realisable. So MO 27861 is **equivalent** to: *does a realisable twisted cycle exist?* — equivalently, *is there a finite abelian T (subject to (R)) and an F_T-cycle?* The equivalence is a reformulation only; it gives no evidence of existence.

(iii) **Scope of the twist.** Twisting enlarges the set of *arrows* (e.g. F_{C_2}(C_4) ≅ C_2 × C_2, whereas Aut C_4 ≅ C_2); it is not proved to enlarge the set of solutions. For n = 2 the condition reads

    F_A(F_B(K)) ≅ K,   L := F_B(K) ≇ K,   A ⊗ Z/d ≅ B ⊗ Z/d  (d = gcd(e(K), e(L))),

plus (R). By Lemma 10 below, p(K_i) is the same prime p ≥ 2 for every member of any twisted cycle, so p | d_ij for all i, j: the "coprime exponents" situation (where (C) would be vacuous) **never occurs on a cycle**. (At the level of local data, (C) does not imply (R): e(K) = 2, e(L) = 3, B = C_2, A = C_3² glues to T* ⊗ Z/6 = C_3 × C_6, which fails (R); by Lemma 10 this data is not a cycle.)

(iv) **Structural constraint (Lemma 10).** If Z(K) ≠ 1 then every prime dividing |Z(F_T(K))| is ≤ p(K). Hence p(K_i) is constant around every twisted cycle (all K_i have Z ≠ 1 by Lemma 7).

(v) **Computational part** (GAP 4.16.1, SmallGroups library, and the order ≤ 511 |Aut| census `search/out/ag_*.txt`).

- *Part A.* There is no twisted cycle of any length n ≥ 2, with arbitrary twists T_i and without assuming (C) or (R), whose members all have order ≤ 511.
- *Part B.* There is no twisted 2-cycle K → L → K with |K| ≤ 200 and |L| ≤ 2000 (arbitrary A, B; (C), (R) not assumed).

Consequence: let H be complete, K_0 finite, K_{j+1} := F_{H^ab}(K_j), and assume H shares no nontrivial direct factor with any K_j. Then Aut^j(H × K_0) ≅ H × K_j, and a witness G = H × K_0 of period n would give an F_{H^ab}-cycle (K_0, …, K_{n-1}) by cancellation. Hence **no such witness exists** when all |K_j| ≤ 511 (any period), or when n = 2 and one of K_0, K_1 has order ≤ 200 and the other ≤ 2000 (rotate the 2-cycle). Here (R) need not hold for H^ab, which is why the searches do not assume it.

## Proof

### Lemma 1 (only T ⊗ Z/e matters)

Let e = e(K) and q: T → T/eT the quotient map. Every homomorphism T → Z(K) kills eT, so precomposition with q is a bijection Hom(T/eT, Z(K)) → Hom(T, Z(K)). It is a group isomorphism and commutes with postcomposition by δ ∈ Aut K, so it identifies the two Aut K-modules. Hence F_T(K) ≅ F_{T'}(K) whenever T/eT ≅ T'/eT', via (γ,δ) ↦ (γ',δ). Also, for T = ⊕ C_{t_k}, Hom(T, Z) ≅ ⊕_k Ω_{t_k}(Z) with Ω_m(Z) = {z : z^m = 1} and the diagonal Aut K-action, and |Hom(⊕C_{a_k}, ⊕C_{b_l})| = ∏_{k,l} gcd(a_k, b_l). `C1_lib.g:TwFMap` builds exactly ⊕ Ω_{t_k}(Z(K)) ⋊ Aut K inside Z(K)^r ⋊ Aut K. ∎

### Lemma 2 (gluing)

Assume (C). For each prime r | E pick i(r) maximising v_r(e_i); let T*_r be the r-part of T_{i(r)} ⊗ Z/r^{v_r(E)} and T* := ⊕_r T*_r. Then T* ⊗ Z/e_i ≅ T_i ⊗ Z/e_i for every i.

*Proof.* Compare r-parts. The r-part of T* ⊗ Z/e_i is T_{i(r)} ⊗ Z/r^{v_r(e_i)} (as v_r(e_i) ≤ v_r(E)). By (C) with d = gcd(e_i, e_{i(r)}), v_r(d) = v_r(e_i), T_{i(r)} ⊗ Z/d ≅ T_i ⊗ Z/d; tensoring with Z/r^{v_r(e_i)} gives the r-part of T_i ⊗ Z/e_i. Primes with v_r(e_i) = 0 and the case e_i = 1 contribute trivially. ∎

Conversely, any such T* forces (C), since both sides of (C) equal T* ⊗ Z/d_ij. Hence "compatible" ⇔ "F_{T*}-cycle for a single T*".

### Lemma 3 (the complete group Hol(C_N))

Let N = p_1⋯p_s be odd and squarefree (N = 1 allowed) with p_i ∤ p_j − 1 for all i ≠ j. Let H := Hol(C_N) = C ⋊ U, C = C_N, U = (Z/N)^×. Then (a) H is complete; (b) H^ab ≅ U ≅ ∏_j C_{p_j − 1}; (c) every nontrivial normal subgroup of H has order divisible by some p_j.

*Proof.* (N = 1: H = 1, trivial.)
1. C_H(C) = C: U acts faithfully, C is abelian, and Dedekind's law gives C_H(C) = C(U ∩ C_H(C)) = C.
2. Z(H) = 1: Z(H) ≤ C, and the doubling automorphism σ ∈ U (N odd) fixes only 1 in C.
3. C is characteristic: gcd(N, ∏(p_j − 1)) = 1, so C is the unique normal Hall subgroup of its order.
4. Every φ ∈ Aut H is inner: φ(U) is a complement to C, so by Schur–Zassenhaus (abelian kernel; Robinson 9.1.2) φ(U) = U^h; replace φ by inn_h^{-1}∘φ. Then φ|_C ∈ Aut C = U is conjugation by some u_0 ∈ U; replace φ by inn_{u_0}^{-1}∘φ, so φ|_C = id, φ(U) = U. For u ∈ U, x ∈ C: uxu^{-1} = φ(u)xφ(u)^{-1}, so u^{-1}φ(u) ∈ C_H(C) ∩ U = 1. So φ = id; with Z(H) = 1 this gives (a).
5. For x ∈ C, σxσ^{-1}x^{-1} = x²x^{-1} = x, so C ≤ H'; H/C ≅ U abelian gives H' = C, H^ab ≅ U ≅ ∏ C_{p_j−1} (CRT). This is (b).
6. If D ⊴ H and D ∩ C = 1 then [D, C] = 1, D ≤ C_H(C) = C, D = 1. So nontrivial D meets C nontrivially. This is (c). ∎

### Lemma 4 (realising the glued twist)

Let E ≥ 1 and t_1 | … | t_s | E, with E odd or all t_j even. For every M there are primes p_1 < … < p_s, all > max(M, E, 3), with gcd(p_j − 1, E) = t_j and p_i ∤ p_j − 1 (i ≠ j). Then U(N) ⊗ Z/E ≅ ⊕ C_{t_j} for N = ∏ p_j. For s = 0 take N = 1.

*Proof.* Let R = rad(E). Choose p_j inductively, each p_j > max(M, E, 3, p_{j−1}) (omit p_{j−1} for j = 1). Write p_j − 1 = t_j m. For each prime r | E: if v_r(t_j) < v_r(E) require r ∤ m (then v_r(p_j − 1) = v_r(t_j)); if v_r(t_j) = v_r(E), no condition. Then gcd(p_j − 1, E) = t_j. The residue a = 1 + t_j u (mod t_j R) must be a unit: primes r | t_j give a ≡ 1 (mod r); for r | R with r ∤ t_j, u must avoid 0 and −t_j^{-1} mod r, possible for r ≥ 3; r = 2 ∤ t_j with 2 | E is excluded by hypothesis. Fix u by CRT. Add p_j ≡ 2 (mod p_i) for i < j; these moduli are coprime to t_j R and to each other (p_i > E, distinct primes) and 2 is a unit mod p_i (p_i > 3). Dirichlet gives a prime p_j above the bound in the combined class. Then p_i ∤ p_j − 1 (i < j), and p_j ∤ p_i − 1 since p_j > p_i. Finally U(N) ⊗ Z/E ≅ ⊕ C_{gcd(p_j−1, E)} = ⊕ C_{t_j}. ∎

### Lemma 5 (Aut of complete × K)

Let H be complete and suppose H and K have no isomorphic nontrivial direct factor. Then Aut(H × K) ≅ H × F_{H^ab}(K).

*Proof* (self-contained; agrees with Bidwell–Curran–McCaughan, Arch. Math. 86 (2006), Thm 3.2). Let φ ∈ Aut(H×K), π the projection to H, U := π(φ(H)), V := π(φ(K)). φ(H), φ(K) commute and generate, so U, V commute and UV = H; U ∩ V is central, so trivial, and H = U × V. Because Z(H) = 1, C_{H×K}(H) = K, hence C(φ(H)) = φ(K); every (v,1), v ∈ V, centralises φ(H) ⊆ U × K, so V × 1 ≤ φ(K). If (v,k) ∈ φ(K) then (1,k) ∈ W := φ(K) ∩ (1×K), so φ(K) = (V×1) × W and V is (isomorphic to) a direct factor of K and of H; hence V = 1, φ(K) ≤ 1×K, and K is characteristic. Thus φ(h,k) = (α(h), γ(h)δ(k)) with α ∈ Aut H (induced on (H×K)/K), δ = φ|_K ∈ Aut K, and γ: H → K a homomorphism; (α(h), γ(h)) commutes with φ(K) = K, so γ(h) ∈ Z(K). Conversely each such (α, γ, δ) with γ ∈ Hom(H, Z(K)) is an injective endomorphism, hence an automorphism. Composition: (α,γ,δ)(α',γ',δ') = (αα', (γ∘α')·(δ∘γ'), δδ'). Let Q = {(α,1,1)} ≅ Aut H ≅ H and F = {(1,γ,δ)} ⊴ (kernel of (α,γ,δ) ↦ α); F ≅ Hom(H^ab, Z(K)) ⋊ Aut K = F_{H^ab}(K). Every α is inner and γ factors through H^ab, so γ∘α^{-1} = γ; thus Q centralises F, Q ∩ F = 1, QF = Aut(H×K), and Aut(H×K) = Q × F. ∎

### Lemma 6 (cancellation)

For finite groups, H × A ≅ H × B implies A ≅ B (Remak–Krull–Schmidt; Robinson 3.3.8).

### Proof of Theorem C1 (i)–(iii)

**(i).** If all T_i ⊗ Z/e_i are trivial take H = 1, so G = K_0 and F_{T_i}(K_i) ≅ Aut K_i. Otherwise (R) gives E odd or all t_j even, so Lemma 4 with M := max_i |K_i| supplies the primes, and H := Hol(C_N) is complete with H^ab ⊗ Z/E ≅ T* ⊗ Z/E (Lemma 3); by Lemma 2, H^ab ⊗ Z/e_i ≅ T_i ⊗ Z/e_i for every i. By Lemma 3(c), a nontrivial direct factor of H is normal of order divisible by some p_j > |K_i|, so H and K_i have no common nontrivial direct factor, for **every** i. By Lemmas 5 and 1, Aut(H × K_i) ≅ H × F_{H^ab}(K_i) ≅ H × F_{T_i}(K_i) ≅ H × K_{i+1}. By induction Aut^j(G) ≅ H × K_{j mod n}; so Aut^n G ≅ G, while Aut G ≅ H × K_1 ≇ H × K_0 by Lemma 6. ∎

**(ii)** is immediate (T_i = 1). **(iii)**: the n = 2 case of (i), with the twist-scope remarks justified by Lemmas 1–2 and 10. The consequence in (v) follows from Lemmas 5, 1 and 6 applied with the fixed twist H^ab.

### Lemma 7 (pruning)

In any twisted cycle: (a) Z(K_i) ≠ 1; (b) |Aut K_i| ≤ |K_{i+1}|; (c) |Hom(T_i, Z(K_i))| = |K_{i+1}| / |Aut K_i|.

*Proof.* (b), (c) from |F_T(K)| = |Hom(T, Z(K))|·|Aut K|. (a): if Z(K_i) = 1 then K_{i+1} = Aut K_i; for centreless X, X ≅ Inn X ⊴ Aut X and C_{Aut X}(Inn X) = 1, so Aut X is centreless and |Aut X| ≥ |X|. Thus K_{i+1}, K_{i+2}, … are centreless with non-decreasing orders; around the cycle all orders are equal, every Aut K_j = Inn K_j ≅ K_j, so K_{j+1} ≅ K_j for all j, contradicting K_1 ≇ K_0. ∎

### Lemma 8 (cheap lower bound)

|Aut L| ≥ |Inn L| · |Hom(L/L'Z(L), Z(L))| / |Z_2(L)/Z(L)|.

*Proof.* For f ∈ Hom(L/L'Z(L), Z(L)), σ_f(x) := x f(x) is an injective endomorphism (x f(x) = 1 ⇒ x ∈ Z(L) ⇒ f(x) = 1), and σ_fσ_g = σ_{fg}; so these form C ≅ Hom(L/L'Z, Z) ≤ Aut L. If inn_y ∈ C then [y, L] ⊆ Z(L), so y ∈ Z_2(L); |Inn L ∩ C| ≤ |Z_2/Z|. ∎

### Lemma 9 (prefilter)

For L = F_B(K): |Z(L)| ≤ |Hom(B, Z(K)^{Aut K})| · |Z(Aut K)|; hence a twisted 2-cycle K → L → K needs |L| ≤ |K| · |Hom(B, Z(K)^{Aut K})| · |Z(Aut K)|.

*Proof.* If (γ,δ) ∈ Z(L), commuting with all (1,δ') gives δ ∈ Z(Aut K) and δ'∘γ = γ, so γ has values in Z(K)^{Aut K}; (γ,δ) ↦ (γ,δ) injects Z(L) into Hom(B, Z(K)^{Aut K}) × Z(Aut K). Then |L|/|Z(L)| = |Inn L| ≤ |Aut L| ≤ |K| because K ≅ F_A(L) ⊇ Aut L. ∎

### Lemma 10 (the largest centre prime cannot increase)

If Z(K) ≠ 1 and p = p(K), then every prime dividing |Z(F_T(K))| is ≤ p. Consequently p(K_i) is the same prime for all members of a twisted cycle, and p divides every e_i.

*Proof.* On Z(L), L = F_T(K), the multiplication is componentwise (γ' has Aut K-fixed values, so δ∘γ' = γ'), so the injection of Lemma 9 is a group monomorphism Z(L) → Hom(T, Z(K)^{Aut K}) × Z(Aut K) and |Z(L)| divides |Hom(T, Z(K))|·|Z(Aut K)|. The first factor has only primes ≤ p. So it suffices to exclude α ∈ Z(Aut K) of prime order r > p; suppose one exists. Since α commutes with Inn K, inn_{α(x)} = inn_x, so f(x) := x^{-1}α(x) ∈ Z(K), and f is a homomorphism (f(xy) = y^{-1}f(x)α(y) = f(x)f(y)). D := f(K) ≤ Z(K) is α-invariant (α∘f = f∘α), and D ≠ 1 since α ≠ 1. For d = f(x), the telescoping product f(x)f(αx)⋯f(α^{r−1}x) = x^{-1}α^r(x) = 1, i.e. ∏_j α^j(d) = 1. If d ∈ C_D(α) this gives d^r = 1, so d = 1 as r ∤ |D|. Hence f|_D is injective (ker f|_D = C_D(α) = 1), so bijective, ker f ∩ D = 1 and K = ker f × D (D central). Both factors are α-invariant, and every β ∈ Aut D extends by the identity on ker f; commuting with these, α|_D ∈ Z(Aut D). Let P ≠ 1 be a Sylow q-subgroup of D (q ≤ p < r), of exponent q^a, with k cyclic summands of order q^a. On the characteristic subgroup P^{q^{a−1}} ≅ C_q^k, Aut P induces all of GL_k(q) (lift matrices to the top summands, fix the rest), so α acts there as a scalar, of order dividing gcd(q − 1, r) = 1 (r > q). Thus α fixes P^{q^{a−1}} ≠ 1, contradicting C_D(α) = 1. So all primes of |Z(F_T(K))| are ≤ p. Along a cycle, Z(K_i) ≠ 1 (Lemma 7), so p(K_{i+1}) ≤ p(K_i) for all i, forcing equality. ∎

## Computational checks

All GAP runs used GAP 4.16.1 under `timeout -s KILL 900` with `-o 8g`. g10 files are in `aletheia\g10`, new ones in `aletheia\g11`.

### Lemma checks

- **Lemma 3** (`g10/C1_check1.g` → `C1_check1_out.txt`, part (a)): |Aut H| = |H|, Z(H) = 1 and H^ab = U(N) for N ∈ {3, 5, 7, 11, 13, 15, 33, 35, 51, 65, 77} (hypothesis holds) and also N ∈ {21, 39, 55} (hypothesis fails; Hol(C_N) is complete for all odd N, Miller). `C1_check1b_out.txt`: completeness also for N = 91 = 7·13. The verifier's `C1v_check.g` reconfirmed N = 3, 5, 7, 11, 13, 15.
- **Lemma 5** (products Aut(Hol(C_N) × K) ≅ Hol(C_N) × F_{U(N)}(K), via `IsomorphismGroups`):
  - N = 15 (`C1_check1_out.txt`): **six** cases true, K ∈ {(4,1), (4,2), (6,2), (8,3), (8,4), (12,2)}. The N = 15, K = (16,3) case was **not** completed (timeout in `C1_check1`, memory limit in `C1_check1b`) and is not claimed.
  - N = 35 (`C1_check1c_out.txt`): three cases true, K ∈ {(4,1), (6,2), (8,3)}.
  - New run `g11/C1v_rev_prod.g` → `C1v_rev_prod.out` (N = 3, T = C_2): true for K ∈ {(16,3), (8,3), (16,4), (12,2), (16,13)}. Negative control: K = (18,3) ≅ C_3 × S_3 **shares the direct factor S_3 ≅ Hol(C_3)**, and indeed |Aut(H×K)| = 144 ≠ 72 = |H × F_T(K)| — the no-common-factor hypothesis is necessary. N = 5 (T = C_4): true for all six K ∈ {(16,3), (8,3), (16,4), (12,2), (18,3), (16,13)} (here (18,3) shares no factor with Hol(C_5)). The N = 7 block was cut off by the 900 s limit before its first result (no `DONE` marker) and is not claimed. In total 11 product isomorphisms are new, including K = (16,3) at N = 3 and N = 5.
- **Lemma 1 / TwFMap**: `C1_check1b_out.txt` (c): TwFMap agrees with the pipeline's FAMap (`evolve/tower.g`) on 81/81 samples.
- **Lemma 4**: `C1_check1b_out.txt` (d): five (E, T) examples, all with pairwise condition true and U(N) ⊗ Z/E = T. The verifier's Python audit (`C1v_audit.py`, rerun below) checks eight prime lists including s = 0 and 128 compatible inputs out of 44,017 gluing tests (Lemma 2).
- **Lemma 10**: new run `g11/C1v_rev_zaut.g` → `C1v_rev_zaut.out`: for every K of order ≤ 200 except orders 128 and 192 with Z(K) ≠ 1, every prime of |Z(Aut K)| is ≤ p(K): 2,018 groups checked, 0 violations, run ended with `DONE total 2018 bad 0`. Independently (`C1v_audit.out`), p(·) never increases on any of the 4,353 Part A edges and strictly drops on 2,762 (trivial centre counted as 1).

### Search (Parts A and B)

Pipeline: `C1_prep.py` builds `C1_lista.g`/`C1_listb.g` from the |Aut| census (complete for every order ≤ 511: the verifier's audit matched all 92,804 IDs against the `nr_` counts); `C1_launch.py` is a restartable parallel driver; Part A runs `C1_search.g`; Part B's **final** driver is `C1_search3.g` (adds the Lemma 9 prefilter and records the Lemma 8 bound; `C1_search2.g` is an earlier version). `C1_analyze.py` writes its report only when given an output path; rerun here as `py -B g10\C1_analyze.py g11\C1v_rev_report.txt`.

**Part A** (vertex set V_A: 1,534 non-cyclic groups of order ≤ 511 with Z ≠ 1, |Aut| ≤ 511, plus C_m, 2 ≤ m ≤ 511; every twist class T/eT with |Hom(T, Z(K))|·|Aut K| ≤ 511). By Lemma 7 every member of a cycle within order ≤ 511 lies in V_A, and every arrow between members is enumerated. Results (`C1v_rev_report.txt`):

- sources done 2,044 / 2,044; 3/3 workers `FINISHED`; 0 errors; 4,353 edges, 2,309 with T ≠ 1;
- all 1,534 plain (T = 1) edges from non-cyclic sources agree with the census;
- 2,613 vertices, 2,613 strongly connected components: **no SCC with ≥ 2 vertices**, so no twisted cycle (a cycle is a closed walk through ≥ 2 isomorphism types). Independently, after deleting loops the verifier's topological sort succeeds;
- loops: plain fixed points (8,3), (12,4), (40,12), (48,48), (84,7), (108,26), (220,7), (240,189), (312,45), (432,533); twisted fixed points F_{C_2}(C_2) ≅ C_2 and F_{C_2}((336,210)) ≅ (336,210). Loops are harmless.

**Part B** (sources: 2,670 non-cyclic groups of order ≤ 200 with Z ≠ 1, |Aut| ≤ 2000, plus C_m, 2 ≤ m ≤ 200 — 2,869 in total; all twist classes B with |F_B(K)| ≤ 2000; necessary screens: Lemma 9, Z(L) ≠ 1, |Inn L| divides |K|, Lemma 8 bound ≤ |K|; then compute Aut L, require |Aut L| divides |K|, and test every A with |Hom(A, Z(L))| = |K|/|Aut L| for IdGroup(F_A(L)) = IdGroup(K)). Results:

- sources done 2,869 / 2,869; 7/7 workers `FINISHED`; 9,134 (K, B) pairs;
- 1,415 `P` records (Aut L computed). The final `D` counters sum to **1,399**; the 16 surplus records are stale pre-restart lines in the old 7-field format for SmallGroup(32, i), i = 10, 11, 12, 29 (2, 11, 2, 1 rows; their final `D` counts are 0 under the stricter `C1_search3.g` filters). All 16 have |Aut L| ∈ [3072, 4.2·10^16] > 32, so none is a candidate. Checked here by a direct scan of the logs;
- 321 records have 512 ≤ |L| ≤ 2000, **none** with |Aut L| dividing |K|; 38 divisibility passes, all with |L| ≤ 336;
- 7 `HIT`s, all fixed points L = K: (2,1) with A = B = C_2, and (8,3), (12,4), (40,12), (48,48), (84,7), (108,26) with A = B = 1. **No 2-cycle with L ≇ K.**

**Independent audit (rerun).** `py -B g11\C1v_audit.py` was rerun (`C1v_rev_audit.out`) and is byte-identical to `C1v_audit.out`: it rebuilds both source sets including cyclic IDs, recomputes every A twist/weight and every B source's twist total and logged partner size from GAP-recomputed centres of all 3,768 sources (`C1v_centres.out`), cross-checks 682 distinct nonempty-twist edges against independent F_m data, and confirms the P-vs-D discrepancy above. The verifier's brute-force two-step search over **all** |K| ≤ 32, |L| ≤ 2000 (different construction of F_T(K)) found only the fixed points (2,1), (8,3), (12,4). The audit checks the B enumeration, not every unlogged filter decision; those filters are necessary conditions proved in Lemmas 7–9.

## Relevance

- MO 27861 ⇔ existence of a realisable twisted cycle ⇔ existence of an F_T-cycle for a single finite abelian T satisfying (R) (Theorem C1 (i)–(ii), Lemmas 1–2). This is a reformulation, not progress on existence.
- Twisting gives more arrows but no proven extra solutions; any twisted cycle has constant largest centre prime p (Lemma 10), so coprime-exponent configurations cannot occur.
- Computationally (conditional on GAP, SmallGroups and the census): no twisted cycle (any twists, any length) with all members of order ≤ 511; no twisted 2-cycle with |K| ≤ 200, |L| ≤ 2000. Hence no witness of the form "complete H × K_0" with H sharing no direct factor with the K_j and all K_j of order ≤ 511, or of period 2 with one member ≤ 200 and the other ≤ 2000. In particular this covers H = Hol(C_N) with any admissible N, extending the plain Aut-cycle exclusion (order ≤ 511) to products with a large complete factor.
- Neither the equivalence nor the searches settle MO 27861.

## Changes from C1_gen.md

1. Placeholders `RESULTS_CHECK1`, `RESULTS_SEARCH`, `RESULTS_RELEVANCE` filled with the recorded and rerun results. The N = 15 product check is reported as **six** cases (not seven); K = (16,3) at N = 15 is explicitly not claimed. K = (16,3) is now verified at N = 3 and N = 5, with a negative control showing the direct-factor hypothesis is needed.
2. The 1,415 vs 1,399 discrepancy in the B logs is explained (16 stale old-format records, all non-candidates); the final B driver is identified as `C1_search3.g`; the analyzer's output-file argument documented.
3. (iii) rewritten: compatibility ⇔ a single effective twist; twisting adds arrows, not proven solutions; coprime exponents make (C) vacuous but not (R), and by the new Lemma 10 cannot occur on a cycle at all.
4. Lemma 4: every prime exceeds max(M, E, 3, p_{j−1}); s = 0 gives N = 1, H = 1. Theorem (i) bound stated accordingly.
5. Lemma 1 uses precomposition with the quotient; Lemma 3 uses the doubling automorphism σ explicitly. Lemma 5 now has a self-contained proof (BCM citation kept as cross-reference).
6. New Lemma 10 (verifier's maximum-centre-prime argument, with full proof) and a GAP check of its key step.
7. The consequence in (v) is stated precisely (fixed twist H^ab, no common direct factor with every K_j, rotation for n = 2).

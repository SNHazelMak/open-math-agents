# Lp5d (round 24, REVISED, obstruct): rank-growth certificates for odd p-groups

## Notation

- p is an odd prime and P is a finite nonabelian p-group.
- a(X) is the p-rank of X, i.e. the largest rank of an elementary abelian p-subgroup.
- F = Φ(P), V = P/F, d = dim V.
- S = Ω₁Z(P), r = dim S.
- K = Ω₁Z(F).
- A = Aut P.
- For a maximum elementary abelian subgroup M of P (|M| = p^{a(P)}), put t = t(M) = dim MF/F and U = MF/F ≤ V.
- For a group W acting on an F_p-module L and w ∈ W of order p, put ν_w = 1 + w + … + w^{p−1}. In characteristic p this equals (w−1)^{p−1}, because C(p−1,j) ≡ (−1)^j mod p.
- A zero pair for (W, L) is a pair of linearly independent w₁, w₂ in an elementary abelian W with ν_{w₁}L = ν_{w₂}L = 0.

All modules are right modules. Conjugation is x^g = g⁻¹xg. Cocycles satisfy f(xy) = f(x)^y f(y), and h(W, L) = dim H¹(W, L).

## Claim

Let p be odd and P a finite nonabelian p-group such that Aut P contains no element of order 2 (for example, Aut P is a p-group). Then S ≤ F, d ≥ 2 and r ≥ 1. Moreover, for every maximum elementary abelian subgroup M of P, with a = a(P) and t = dim MF/F:

- **(A)** a(Aut P) ≥ a + (t−1)r.
- **(B)** For every normal subgroup N of P with M ≤ N:
  - a(Aut P) ≥ a − r + dim H¹(P/N, Ω₁Z(N)).
  - If also F ≤ N, dim P/N ≥ 2, and (P/N, Ω₁Z(N)) has a zero pair, then dim H¹(P/N, Ω₁Z(N)) ≥ r+1.
- **(C)** Suppose t = 1. Put L = C_K(M) and W = P/MF, and let B = {m ∈ M ∩ C_P(F) : [x,m] ∈ L for all x ∈ P}.
  - L is a P-invariant subgroup with L ≤ B, and ε := log_p|B:L| ∈ {0,1}.
  - a(Aut P) ≥ a + h(W, L) − ε.
  - If d = 2 then ε = 0.

**Consequently, if a(Aut P) ≤ a(P), then every maximum elementary abelian M of P satisfies all of the following:**

1. t ≤ 1.
2. dim H¹(P/N, Ω₁Z(N)) ≤ r for every normal N ⊇ M.
3. For every N with MF ≤ N and dim P/N ≥ 2, (P/N, Ω₁Z(N)) has no zero pair.
4. If t = 1 and d = 2, then L = C_K(M) is a free F_p[C_p]-module of rank r for W = P/MF ≅ C_p. Hence |L| = p^{pr} and a(P) ≥ pr+1.
5. If t = 1 and d ≥ 3, then h(W, L) ≤ 1 and (W, L) has no zero pair.

By g23/L2p4, a(Aut P) ≥ a(P) for every nonabelian p-group. So conditions 1–5 hold for every member of a periodic Aut-orbit of odd-order p-groups, since every member and every automorphism group in such an orbit is a p-group. Any odd p-group violating 1–5 has a(Aut P) > a(P) and lies on no such orbit.

**Computation.** Among p-groups with p-group Aut of order 5⁵ (1 group), 3⁵ (0 groups) and 3⁶ (30 groups), the conditions certify strict growth for all except SmallGroup(729,90). In the scanned ranges at order 3⁷, the only further group escaping (A)–(C), with (B) taken over *all* normal $N\supseteq M$, is SmallGroup(2187,119). Direct GAP computation gives $a(\operatorname{Aut}P)>a(P)$ for all 3⁷ candidates left by the older, Frattini-restricted scan, so none is an orbit member. Exact coverage is given below.

## Proof

### Step 0: basic facts

**S ≤ F.** If s ∈ S∖F, pick a maximal subgroup H ⊇ F with s ∉ H. Since s is central of order p, P = H × ⟨s⟩. The map (h, s^i) ↦ (h, s^{−i}) is then an automorphism of order 2 (p odd), which contradicts the hypothesis.

**d ≥ 2 and r ≥ 1.** If d = 1 then P is cyclic, so d ≥ 2 as P is nonabelian. r ≥ 1 because Z(P) ≠ 1.

**S ≤ M.** S·M is elementary abelian because S is central and elementary. Maximality of M then gives S ≤ M. It follows that M ∩ Z(P) = S, since M ∩ Z(P) is central and elementary.

**Inner part.** Put I_M = {ι_m : m ∈ M}, where ι_m(x) = x^m. Then I_M ≅ M/(M∩Z(P)) = M/S is elementary abelian of dimension a − r.

**General principle.** Let X₁, …, X_k be pairwise commuting elementary abelian subgroups of A. Then X₁⋯X_k is elementary abelian. So dim(XY) = dim X + dim Y − dim(X∩Y) for commuting X, Y.

**Central shifts.** For σ ∈ Hom(P, S) with σ(F) = 1, define ε_σ(x) = x·σ(x).
- ε_σ is an endomorphism because σ(x) is central.
- ε_σ is injective. If xσ(x) = 1, then x ∈ S ≤ F, so σ(x) = 1 and x = 1.
- ε_σ ∘ ε_τ = ε_{σ+τ}, because σ(S) = 1. So these maps form an elementary abelian group E ≅ Hom(V, S) of dimension dr.
- E commutes with I_M: ε_σ(x^m) = x^m σ(x) = (xσ(x))^m.

### Step 1: proof of (A)

Suppose ι_m = ε_σ.
- On F, ε_σ is the identity, so m ∈ C_P(F).
- On M, ι_m is the identity (M is abelian), so σ vanishes on MF/F = U.

Hence dim(I_M ∩ E) ≤ dim Hom(V/U, S) = (d−t)r. Therefore

a(A) ≥ dim(I_M E) ≥ (a−r) + dr − (d−t)r = a + (t−1)r.

This is the bound (1) of g21/Lop2, reproved here.

### Step 2: proof of (B), first part

Let N ⊴ P with M ≤ N, let Q = P/N, and let L_N = Ω₁Z(N). L_N is characteristic in N, so it is normal in P. N acts trivially on it, so L_N is an F_pQ-module. Put ℓ = dim L_N.

**(i) The groups D_N.** For f ∈ Z¹(Q, L_N), define φ_f(x) = x·f(xN).
- φ_f is a homomorphism: φ(x)φ(y) = x f(x) y f(y) = xy·f(x)^y f(y) = xy f(xy).
- φ_f is injective. If x f(xN) = 1, then x ∈ L_N ≤ N, so f(xN) = f(1) = 0 and x = 1.
- φ_f fixes N pointwise and preserves each coset xN, since f(xN) ∈ L_N ≤ N. Hence φ_f∘φ_g(x) = x g(xN) f(xN), i.e. φ_f∘φ_g = φ_{f+g}.

So D_N = {φ_f} ≅ Z¹(Q, L_N) is elementary abelian.

The fixed points are L_N^Q = L_N ∩ Z(P). This contains S, because S ≤ M ≤ N and S ≤ Z(N) give S ≤ L_N. It is contained in S because it is central and elementary. So L_N^Q = S, and

dim D_N = dim B¹ + h = (ℓ − r) + h_N, where h_N = dim H¹(Q, L_N).

**(ii) D_N commutes with I_M.** For m ∈ M ≤ N we have φ_f(m) = m. Hence φ_f(x^m) = φ_f(x)^m.

**(iii) I_M ∩ D_N = ι(L_N) := {ι_l : l ∈ L_N}, of dimension ℓ − r.**
- Suppose ι_m = φ_f. Then m centralises N, because φ_f is the identity on N. Since m ∈ N has order dividing p, m ∈ Ω₁Z(N) = L_N.
- Conversely, L_N centralises M ≤ N. So L_N M is elementary abelian and L_N ≤ M by maximality. For l ∈ L_N we have ι_l(x) = x[x,l], and xN ↦ [x,l] is a well-defined (N centralises l) principal cocycle with values in L_N. So ι_l ∈ D_N.
- dim ι(L_N) = ℓ − dim(L_N ∩ Z(P)) = ℓ − r.

**(iv) The bound.**

a(A) ≥ dim(I_M D_N) = (a−r) + (ℓ−r+h_N) − (ℓ−r) = a − r + h_N.

### Step 3: Lemma A (proof of (B), second part, and of (C) for d ≥ 3)

**Lemma A.** Let W be elementary abelian and L an F_pW-module with L^W ≠ 0, and put r_L = dim L^W. If (W, L) has a zero pair w₁, w₂, then h(W, L) ≥ r_L + 1.

*Proof.*

**Reduction to rank 2.** Choose a complement W'' to ⟨w₁,w₂⟩ in W. Inflation H¹(W/W'', L^{W''}) → H¹(W, L) is injective. In W/W'' ≅ ⟨w₁,w₂⟩:
- the images of w₁, w₂ form a zero pair for L^{W''} ⊆ L;
- (L^{W''})^{W/W''} = L^W.

So we may assume W = ⟨x, y⟩ ≅ C_p², with ν_x L = ν_y L = 0.

**Rank-2 case.** Put C = ⟨x⟩ and Q = W/C = ⟨ȳ⟩. Inflation–restriction gives the exact sequence

0 → H¹(Q, L^C) → H¹(W, L) → H¹(C, L).

**The inflation term.** For the cyclic group Q of order p, H¹(Q, L^C) = ker ν_y / (y−1)L^C. Here ν_y kills L^C, so the dimension is dim L^C − rank(y−1 | L^C) = dim (L^C)^Q = r_L.

**The restriction is nonzero.** A cocycle on W is determined by a = f(x) and b = f(y) subject to the Fox relations of ⟨x,y | x^p, y^p, [x,y]⟩:
- ν_x a = 0;
- ν_y b = 0;
- a(y−1) = b(x−1).

The first two hold automatically. Also H¹(C, L) = ker ν_x/(x−1)L = L/(x−1)L =: L_C, and L_C ≠ 0 since L ≠ 0. The p-group Q acts on the nonzero F_p-space L_C, so it has a nonzero fixed vector. Pick a ∈ L whose image in L_C is fixed and nonzero. Then a(y−1) ∈ L(x−1), say a(y−1) = b(x−1). The pair (a, b) is a cocycle whose restriction to C is the nonzero class of a.

**Conclusion.** By exactness,

h(W, L) = dim(inflation image) + dim(restriction image) ≥ r_L + 1. ∎

**Application to (B), second part.** Let F ≤ N, so that Q = P/N is elementary abelian. Step 2 showed L_N^Q = S, of dimension r ≥ 1. Lemma A then gives h_N ≥ r + 1 whenever a zero pair exists.

### Step 4: proof of (C)

Let t = 1, take y ∈ M∖F, and put L = C_K(M) and W = P/MF.

**L is P-invariant.**
- K is characteristic in F, so K is normal in P.
- F centralises K, so L = C_K(MF).
- MF ⊇ F is normal because V is abelian.
- MF acts trivially on L, so L is an F_pW-module.

**Placing S.** S ≤ K, since S ≤ F is central and elementary, and S centralises M. So S ≤ L. Also L ∩ Z(P) = S, so L^W = S.

**L ≤ B.** L·M is elementary abelian, so L ≤ M by maximality. L ≤ K ≤ Z(F) gives L ≤ C_P(F), and [P, L] ≤ L because L is normal. Hence L ≤ B.

**B ∩ F = L.** If m ∈ B ∩ F, then m ∈ M ∩ Z(F) has order p and centralises M, so m ∈ C_K(M) = L. Hence B/L embeds in MF/F = U. This shows ε ≤ dim U = 1.

**B is a subgroup.** It is the preimage of I_M ∩ D in (ii) below.

**Three commuting groups.** Consider:
- I_M;
- D = {φ_f : f ∈ Z¹(W, L)}, with φ_f(x) = x f(xMF). As in Step 2, this is elementary abelian of dimension ℓ − r + h, where ℓ = dim L and h = h(W, L). It fixes MF pointwise, so it commutes with I_M.
- E₀ = {ε_σ : σ ∈ Hom(P/F, S), σ = 0 on a fixed complement C₀ of U in V}. This has dimension r.

E₀ commutes with I_M by Step 0. It commutes with D because σ(S) = σ(L) = 1, as S, L ≤ F, and σ(x) is central:
- φ_f(ε_σ x) = xσ(x) f(xMF);
- ε_σ(φ_f x) = x f(xMF) σ(x).

**(i) dim(I_M ∩ D) = ℓ + ε − r.**
- If ι_m = φ_f, then ι_m is the identity on MF, so m ∈ C_P(F) ∩ M. Also [x,m] = f(xMF) ∈ L for all x, so m ∈ B.
- Conversely, for m ∈ B, the map xMF ↦ [x,m] is a well-defined cocycle into L: [xy,m] = [x,m]^y[y,m], and m centralises F and M. So ι_m ∈ D.
- Hence I_M ∩ D ≅ B/(B∩Z(P)) = B/S, of dimension (ℓ + ε) − r.

**(ii) I_M D ∩ E₀ = 1.** Suppose ι_m φ_f = ε_σ.
- Evaluate on F: the left side gives x^m and the right side gives x. So m ∈ C_P(F).
- Evaluate on y ∈ M: the left side gives y^m = y, since M is abelian and φ_f fixes MF. The right side gives yσ(y). So σ(y) = 1.
- σ vanishes on F, on C₀ and on y, so σ = 0.

**(iii) The bound.** Combining (i) and (ii),

a(A) ≥ (a−r) + (ℓ−r+h) − (ℓ+ε−r) + r = a + h − ε.

**(iv) d = 2 ⇒ ε = 0.** Suppose ε = 1, and take y' ∈ B∖F. Since d = 2 and y'F ≠ 1, there is x with P = ⟨y', x⟩. Every conjugate y'^g = y'[y',g] lies in y'L ⊆ M, since L ≤ M. So the normal closure Y of y' lies in M; Y is normal and elementary abelian, and P/Y = ⟨xY⟩ is cyclic.

We show that such a P has an involutory automorphism, which contradicts the hypothesis. This is the involution observation of g21/Lop2; here is a self-contained proof.

- Let q = |P:Y| and z = x^q ∈ Y. Let T be the action of x on Y; T is unipotent.
- ⟨Y, x | Y elementary abelian, y^x = T(y), x^q = z⟩ presents P. It maps onto P, and every element of the presented group is y x^i with 0 ≤ i < q, so its order is at most |P|.
- Decompose Y = ⊕ F_p[T]e_j as a sum of Jordan blocks of sizes n_j. Let σ_j be the ring automorphism g(T) ↦ g(T⁻¹) of F_p[T]/(T−1)^{n_j}; it has order dividing 2.
- Define θ(g(T)e_j) = (−1)^{n_j} σ_j(g) e_j. Then θ² = 1 and θT = T⁻¹θ.
- On the socle spanned by (T−1)^{n_j−1}e_j:
  θ = (−1)^{n_j} (T⁻¹−1)^{n_j−1} = (−1)^{n_j}(−1)^{n_j−1}T^{−(n_j−1)}(T−1)^{n_j−1} = −1.
  So θ = −1 on Y^T, and in particular θ(z) = z⁻¹.
- Hence y ↦ θ(y), x ↦ x⁻¹ respects all relations:
  - (θy)^{x⁻¹} = T⁻¹θy = θ(Ty);
  - (x⁻¹)^q = z⁻¹ = θ(z).
- So it defines an endomorphism. It is onto, so it is an automorphism. Its square is 1.
- It is nontrivial, because x ∉ Y (P is nonabelian), so x has odd order > 1 and x⁻¹ ≠ x.

### Step 5: proof of the Consequently part

Assume a(A) ≤ a.

- **Condition 1.** (A) with r ≥ 1 forces t ≤ 1.
- **Condition 2.** (B) forces h_N ≤ r.
- **Condition 3.** By Lemma A, a zero pair would force h_N ≥ r+1, contradicting condition 2.
- **Conditions 4 and 5 (t = 1).** (C) gives h ≤ ε ≤ 1.
  - **d ≥ 3.** W ≅ V/U has dimension d−1 ≥ 2, and L^W = S has dimension r ≥ 1. A zero pair would give h ≥ r+1 ≥ 2 by Lemma A, which is impossible.
  - **d = 2.** Here ε = 0, so H¹(W, L) = 0 with W = ⟨w⟩ ≅ C_p. Decompose L into Jordan blocks for w, each of size n ≤ p.
    - A block of size n < p is killed by ν_w = (w−1)^{p−1} and has (w−1)-image of codimension 1. It contributes 1 to H¹ = ker ν_w/(w−1)L.
    - A block of size p contributes ker ν_w = (w−1)·block, i.e. 0.
    - So H¹ = 0 iff all blocks have size p, i.e. L is free. Its rank is then the number of blocks, which is dim L^W = r.
  - Then |L| = p^{pr}. Since L ≤ M and y ∈ M∖L (y ∉ F), a ≥ pr + 1.

**Orbit corollary.** In a periodic Aut-orbit of odd-order p-groups P₀ → P₁ = Aut P₀ → … → P_k ≅ P₀, every Aut P_i is a p-group, so it has no involution. By g23/L2p4, a(P_{i+1}) ≥ a(P_i) for all i, and the cycle forces equality. Hence each P_i satisfies conditions 1–5. ∎

## Computational checks

All scripts are in `g24\`. Each reads `Lp5d_lib.g`, which loads the trusted `screenlib.g` and runs ScreenSelfTest. Automorphism groups are computed as `Image(IsomorphismPcGroup(AutomorphismGroup(P)))`. All runs used `timeout -s KILL 900`.

**Library functions** (`Lp5d_lib.g`):
- `Lp5dMaxEA` gives a(P) and the maximum elementary abelian subgroups up to conjugacy, by centraliser recursion.
- `Lp5dH1` computes H¹ for elementary abelian W from the equations c_iX_j = c_jX_i and c_iν_i = 0, with the coboundary dimension being k − dim of the fixed space.
- `Lp5dH1Gen` computes general H¹(P/N, L) by Fox calculus on a presentation.
- `Lp5dZeroSpan` computes the span of {w : ν_wL = 0}.
- `Lp5dAnalyseM2` tests (A), (B) for every N with MF ≤ N < P (both the h_N part and the zero-pair part), and (C) with exact ε. It raises an Error if ε > 1.
- `Lp5dGeneralB` tests (B) for every normal N ⊇ M.
- `Lp5dHasEA` checks a(Aut P) > a(P) directly.

Every computed certificate is a sufficient condition. It is checked against the direct value: the scripts call ScreenFail if a certified group fails a(Aut P) > a(P) directly. No such failure occurred.

**Results**

1. **`Lp5d_check1.g/.out`** (preliminary criteria, all p-Aut groups of order 5⁵, 3⁵, 3⁶; SCREEN PASS):

   | Order | p-Aut groups | Certified (t=0 / t=1) | Residual |
   |---|---|---|---|
   | 5⁵ | 1 (3125#38) | 1 | none |
   | 3⁵ | 0 | – | – |
   | 3⁶ | 30 | 29 (26 / 3) | 729#90 |

   Direct a(Aut) > a held for all 31 groups.

2. **`Lp5d_check4.g/.out`** (final criteria (A)/(B)/(C) via `Lp5dRecheck`, whose (B) subscan is restricted to $F\leq N<P$; SCREEN PASS):
   - All 31 groups are certified except 729#90.
   - Typical certificate: N = MF with h_N > r ("b-h"), often also with a zero pair ("b-z"). For example:
     - 3125#38: h_F = 2 > r = 1, and a zero pair exists.
     - 729#135: h_F = 9 > 3.
     - 729#361 (t = 1): h_{MF} = 3 > r = 2.
   - Every b-z certificate also carries a b-h certificate, as Lemma A predicts.

3. **`Lp5d_check5.g/.out`** (SCREEN PASS):
   - **Consistency:** H¹(V, K) computed by `Lp5dH1` and by the independent Fox-calculus `Lp5dH1Gen` agree on 3125#38 and 729#31, 41, 90, 135, 173, 414, 467 (values 2, 3, 4, 1, 9, 5, 3, 8).
   - **(B) over all normal N ⊇ M for 729#90:** no violation. 729#90 has class 4, Z ≅ C₉, Φ = SmallGroup(81,11), K ≅ C₃³ = M (the unique maximum, so t = 0), exponent 27 and 19 normal subgroups.
   - So 729#90 is a genuine residual for (A)–(C), yet it has a(Aut) > a by direct computation.

4. **`Lp5d_check2.g/.out`** (5⁶, preliminary criteria plus direct check, killed at 900 s).
   - Coverage: ids 1 through at least 256, the last p-Aut group reported.
   - p-Aut groups found: 15625#186, 187, 206, 215, 232, 256.
   - All six are certified, and all six have direct a(Aut) > a.

5. **`Lp5d_check3a.g/.out` and `Lp5d_check3b.g/.out`** (3⁷, preliminary criteria, no direct check, killed at 900 s).
   - **3a** covers ids 1 through at least 1063 (block TOTAL lines for 1–250, 251–500, 501–750 and 751–1000).
     - It found 156 p-Aut groups; 136 are certified and 20 are residual.
     - The 20 residual ids are 119, 227, 230, 232, 234, 269, 332, 333, 334, 338, 343, 344, 345, 346, 347, 353, 355, 356, 376, 377.
   - **3b** covers ids 4751 through at least 4833. It found 40 p-Aut groups, all certified; 39 of them via t = 1.

   **`Lp5d_check6.g/.out` and `Lp5d_check7.g/.out`** (SCREEN PASS) rerun those 20 groups with the Frattini-restricted subscan and the direct check:
   - all 20 remain residual for that restricted scan;
   - all 20 have direct $a(\operatorname{Aut}P)>a(P)$;
   - all have $d=2$, $r=1$ and a unique maximum $M$ (two for #234) with $t=0$, and class 4–5.

6. **Unrestricted (B) re-screen.** The independent screen `Lp5d_s1_screen.g` applied (B) to all normal $N\supseteq M$, not merely those containing $F$. It found that 19 of the 20 order-3⁷ groups above are certified by a normal subgroup $N=M$ of order 81 which does **not** contain $F$: for every such group $a=3$ or 4, $r=1$, and $\dim H^1(P/N,\Omega_1Z(N))=2$, hence $a-r+h>a$. The sole uncaught order-3⁷ group is SmallGroup(2187,119). For example, at SmallGroup(2187,227), $N=M$ has order 81, $a=4$, $r=1$, and independent GAP computations (the screen's Cayley-graph calculation and `OneCocycles`) both give 243 cocycles, 27 coboundaries, and hence $h=2$.

   The original screen nevertheless failed only its final residual-classification assertion, because that assertion still expected all 21 groups left by the Frattini-restricted scan. Changing the expected residual set to $\{(729,90),(2187,119)\}$ gives `SCREEN PASS`: 51 groups, 71 maximum elementary subgroups, 975 normal-subgroup tests, 345 zero-pair tests, and exactly 2 residuals. The mutant deleting the $-\varepsilon$ correction in (C) correctly fails on SmallGroup(729,467): $a=3$, $h=6$, $\varepsilon=1$, while $a(\operatorname{Aut}P)=8$; deleting the correction predicts 9.

   **Total over scanned ranges:**
   - 233 p-Aut groups;
   - 231 certified by the unrestricted form of (A)–(C);
   - 2 residual: SmallGroup(729,90) and SmallGroup(2187,119);
   - both residuals have $a(\operatorname{Aut}P)>a(P)$ by direct computation.

   The preliminary criteria used in check1/2/3 are special cases of the Claim, so their certificates are valid. The 19 newly certified order-3⁷ groups use a genuine additional case of (B), namely normal $N\not\supseteq F$:
   - t ≥ 2 is (A).
   - For t = 0, "h_F > r" is (B) with N = F, and "zero-span ≥ 2" is (B), second part, with N = F.
   - For t = 1, "h > 1" gives h > ε, which is (C).

**Residual family observed.** Both groups residual for the unrestricted criteria have:
- d = 2;
- r = 1;
- t = 0 for every maximum M (M ≤ Φ(P), so M ≤ K by maximality);
- h(V, K) ≤ 1 with no zero pair.

These are 2-generator, maximal-class-like groups with cyclic centre. For both residual groups $a(\operatorname{Aut}P)>a(P)$ holds by direct computation, so strict growth is not explained by $I_M D_N E$ alone. The extra elementary abelian rank comes from automorphisms acting nontrivially on $V$.

## Relevance

L_odd asks whether a nonconstant periodic Aut-orbit of odd-order p-groups exists. With L2p4 (a_p is constant on such orbits), this theorem reduces L_odd to the explicit residual class R_p: odd p-groups P with Aut P a p-group, a(Aut P) = a(P), and every maximum elementary abelian M satisfying conditions 1–5. In particular:

- t ≤ 1;
- h_N ≤ r for all normal N ⊇ M;
- no zero pairs;
- if t = 1 and d = 2, then C_K(M) is F_p[C_p]-free and a ≥ pr+1 ≥ p+1.

Computation shows that, in the ranges above, the only groups escaping the unrestricted certificates are SmallGroup(729,90) and SmallGroup(2187,119), and they lie in $\{d=2,r=1,M\leq\Phi(P)\}$. Each still has $a(\operatorname{Aut}P)>a(P)$, so $R_p$ has empty intersection with the scanned ranges.

The theorem strictly sharpens the round-21 criteria:
- (B) needs no ε and applies to every normal N ⊇ M;
- Lemma A replaces J^{p−1}L = 0 by just two independent norm-zero elements, with a short inflation–restriction proof;
- (C) gives ε = 0 in the 2-generator case.

The next step is to handle the class {d = 2, r = 1, M ≤ Φ(P)} with automorphisms inducing nontrivial unipotent maps on V = P/Φ(P).

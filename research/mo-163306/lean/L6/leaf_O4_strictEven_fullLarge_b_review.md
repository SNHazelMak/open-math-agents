# Review of L6b `leaf_O4_strictEven_fullLarge_b_draft.md` (adversarial)

**Verdict: accept as a split only. The leaf is NOT closed.** The draft says
it is partial, and four residual rows remain (§8 I–IV). I checked every
sub-closure and restriction it claims, and each is correct. The citations
are to accepted material: L3 §§2,3,7, L4b fullLarge §1, the L5 A0, A1,
Γ, Γ_J and S6 (CD inequality), and CASETREE F4 and F13. Nothing is
taken from a do-not-cite list, and L3 §9 is explicitly avoided.

## 1. Mechanical screen (GAP 4.16.1, rerun by the reviewer)

| script | draft claim | rerun | status |
|---|---|---|---|
| `fullLarge_b_upper.g` | `[33770,22455,1752,17545,3259,0]`, time cutoff at 64 | 32: `[13638,9498,976,7172,1370,0]`; cumulative after the 64 sample `[48012,33747,2572,28265,3555,288]` | no assertion failed. The counters depend on the cutoff (this machine reached more of the order-64 sample). See note (a). |
| `fullLarge_b_norm.g` | 6 small actions plus 4 Jordan actions, 8 equalities | `[6,6,6]`, `[10,8,16]` | matches |
| `fullLarge_b_even.g` | 507/454, 24/3; controls (2,2,4) and (4,2,4) | identical | matches |
| `fullLarge_b_chain.g` | nullities ≤ 1; 540/180 | 9,27,81,243,729 and 49,343 prefixes; head and tail nullities 9,15,45,111,171 and 49,91; `[540,180]` | matches |
| `fullLarge_b_quot.g` | 43 constant profiles, all index 2 | `[64,43]` for q = 2,4,8 | matches |
| `fullLarge_b_three.g` | 105/24; triples; 16/96 | `[105,24]`; `[1,2,16],[2,2,24],[2,4,16],[2,4,16]`; `[16,96]` | matches |

**Independent check (reviewer).** I tested the §2 lemma directly: if
D ⊴ Y and Y = D·Z_r(Y), then D ∩ Z_r(Y) = Z_r(D) and γ_{r+1}(Y) = γ_{r+1}(D).
I ran it over all r, on all nonabelian groups of orders 16 and 32 and every
7th group of order 64. That is 10,279 (D, r) pairs, of which 5,155 satisfy
the hypothesis. There were 0 failures.

(a) In §9 the draft says the (i+2)-nd terms "were trivial in this sample".
That is an artefact of where the timing cut off the run. In the longer
rerun, 288 cases had nontrivial γ_{q+2}(P), and the asserted equality
γ_{q+2}(P) = γ_{q+2}(N) still held in every one. This is cosmetic.

## 2. Proof audit

**§1 (inputs).** The inputs are consistent with L4b §1:
- the injection z_v with image the plane Z ≤ R;
- C_P(B) = H and C_P(T_0) = HC;
- the strict CD bound outside H, and outside J in a line;
- A = L/XC_0 is faithful on T_0.

The bound ℓ ≥ 3 is L3 §3.

**§2, (1): c−1 ≤ p ≤ ℓ ≤ c. Correct.**
- The upper-centre supplement lemma (both identities) is proved by the
  induction [γ_{j+1}(Y), Z_i(Y)] ≤ Z_{i−j−1}(Y).
- Index comparison gives N = D·Z_p(N), so [Z_p(M), N] ≤ S and
  Δ_N^{p+1}B ≤ γ_{p+2}(N). Then A0 gives γ_{p+2}(P) = γ_{p+2}(N), which is
  the forbidden Γ case when p+2 ≤ c.
- Corollaries: c = ℓ+1 forces p = ℓ and K_M = K_N = K_D; p = c−1 forces
  K_M = K_D.

**§3, (3): A noncyclic for m ≥ 3. Correct.** The Jordan-type bound
4^{d−1} ≤ [T_0 : C_{T_0}(g)] ≤ k, combined with L3 §7 noncyclicity, gives it.

**§4, (4)–(7b). Correct.**
- γ_c(FJ) = K_D, and γ_c(E_v) = K_D·A_v.
- The intrinsic V(Y) and (6).
- First closure: K_M = K_D together with V_v^* = K_D on one line gives
  descent by F13 (a common value, the same actual subgroup on every line).
- The weak-direction inequality (7), and the constant-a_v consequence at
  index two.
- (7a) and (7b): the additive map v ↦ [b_v,t] from the Klein group cannot
  equal t^q on all three directions. I checked containment of the line
  denominator and that the quotient has exponent dividing 2q.

**§5. Correct.**
- Silent-lift cut (8): A0 and A1 give γ_r(N) = K_r = γ_r(D)·Y. The line
  rule γ_r(V(G_v))·[G_v, _{r−1}J] lies in K_r, so a single line with
  γ_r(D) ≤ γ_r(V(G_v))·Y gives descent.
- Top-term absorption (9) is correct as stated.
- The K_D = 1 consequences: ℓ = c, K_M ≤ γ_{c−1}(J) ≤ W, K_M ≤ R,
  A_v ≠ 1, and K_M ⊄ Y.

**§6: the maximal augmentation-length cell is impossible, so (10) holds:
Δ_L^{m−1}(T_0/U) = 0 and ℓ ≤ m+1. Correct, checked line by line.**
- §6.1: the binary bracket induction.
- §6.2: the uniserial chain. Every drop has index 2: 2T_0 ≤ E_2 by
  noncyclicity of T_0/U (L3 §7), and 2B ≤ E_{j+1}. The image of λ_{m−1}
  is a line ⟨y⟩. Weight-(ℓ−1) words in L act trivially by the fixed-index
  bound. B_* has index 2, is P-normal and contains an exterior silent b_0,
  so y ∈ K.
- §6.3: f(C_0) ≤ FJ and p_* ∈ E_{m−1} − U, so [U,P] ≤ K. Next,
  [E_{m−1}, P] ≤ K, because a maximal-class quotient Π of order 2k would
  make A cyclic, contradicting (3).
- §6.4: Δ_N^{ℓ−1} b_0 ≤ K ∩ U contradicts Γ at r = ℓ.

**§7: c = 3 with K_D = 1. Correct; this closes the subcells a > k and m ≤ 4.**

*7.1*
- g² ∈ wU for g ∈ L − L_0, since odd squares lie outside D.
- C_0 ≤ L_0.
- p_* = f^{-1}(u) ∈ T_0 − U, via f(C_0) ≤ FJ and C_B(C_0) = T_0.
- Z(H_0) = U⟨p_*⟩.
- D′ ≤ U, Q abelian, Q² = ⟨wX⟩, and Q ≅ C4 × C2^{log₂a − 1}.
- H_0 is intrinsic and ζ ∈ R.
- E_v is the "square-one" subgroup of G_v/J. Here d_v is central, and
  d_v ≠ t²J by equality of the square-subgroup orders across lines.

*7.2*
- (12) follows from g² − 1 = (g−1)² + 2(g−1) and the commutation of the
  actions of g and h on B (since [g,h] ∈ U ≤ H).
- At least one m_h ≠ 0.
- The case analysis of γ_3(E_v).
- ζ ∉ Z: if ζ ∈ Z, the orders force m_h ≡ 0.
- The m_h span the dual of the input plane, giving
  K_M = Z + ⟨ζ⟩ of order 8.
- ρ = 0 via the square subgroup of Φ(E_v), which is generated by λ_g ρ(v).
- N = C_{G_v}(Φ(J)) uses g² ∈ Φ(J) ∩ wU.
- M′ ≤ B and N′ ≤ C.

*7.3*
- [T, t] ≤ B ∩ C = U, and [T, t²] ≤ ⟨z⟩ ∩ f(Z) = 1.
- If a > k: C_C(T) = C_1W by strict CD for JT > J, so C_J(T) = XW and
  t² ∈ FXW ≤ D, which is impossible. Hence a = k.

*7.4*
- t² = f_0 c_*. The maps Y_v and Y_v + z_v are injective, because
  C_C(b_v) = C_1 has index 4.
- z ≠ ζ (otherwise F13 descent through [Z(H_0),M] / [Z(FJ),N] = ⟨z⟩).
- z ∉ K_M (otherwise the intrinsic z ∈ γ_3(E_v) separates the lines).
- (13): I re-derived it from it − ti = (action of w^{σ_i}), with
  2αb_v ∈ ⟨z⟩.
- The membership ν_v ∈ S reduces to the intrinsic test G_v′ ≤ N′E_v′U,
  using FJ′ ≤ U and N′ ∩ B ≤ U.
- The resulting scalar argument makes one of the two injections have image
  of order ≤ 2. So dim E ≥ 5 and m ≥ 5.
- z ∈ J′: if not, the subgroup A_1 of index ≤ 16 fixes a five-dimensional
  space, contradicting the L5 S6 CD inequality.

*7.5, (14)*
- Z = [B, Φ(M)], and f(Z) = [C, Φ(N)] is intrinsic.
- ⟨z_v⟩ = [Φ(J), G_v].
- Z ∩ f(Z) = 1 by F13. Z ∩ K_N = 1 because two planes in a 3-space would
  have to meet.
- K_N ≤ W ∩ C_1 = R.
- The order count:
  |P| = 32a²|X| ≥ 32k⁴·2|R| ≥ 2^31.

*7.6 (nontransport; constraints only)*
- The exterior b with f(b) ∈ C_1 produces an element of H′ in uR.
- J′ ≤ R, so no kernel isomorphism maps R to R.
- z, ζ ∈ H′ ∩ J′ and |J′| ≥ 16.
- [f(b), t²] ∈ H′ − 1.

**§8 table: exhaustive and consistent.**
- By (1), c ∈ {ℓ, ℓ+1}.
  - c = ℓ+1 gives row I, with p = ℓ and K_M = K_N = K_D ≠ 1; K_D = 1
    would force ℓ = c.
  - c = ℓ splits into II (K_M = K_D) and III/IV (K_M > K_D, which forces
    p = c by the p = c−1 corollary). III and IV are separated by A_ℓ ≤ Y.
- In III, (8) gives K_M = K_N, and K_D ≠ 1 because K_M ⊄ Y when K_D = 1.
- The c = 3, K_D = 1 cell lies in IV.

## 3. Status

- **Closed (verified) sub-branches:**
  - the maximal augmentation-length cell;
  - p ≤ c−2;
  - the §4 first-closure, (7a) and (7b) descent cells;
  - the §5 silent-lift and (9) absorption cells;
  - the c = 3, K_D = 1 subcells a > k and m ≤ 4.
- **Still open:** rows I–IV, under:
  - k ≥ 8, saturated S, (1), (3), (7), (10);
  - failure of every §4–5 test;
  - in IV with c = 3 and K_D = 1, also (11), (14) and §7.6.

The leaf is not closed.

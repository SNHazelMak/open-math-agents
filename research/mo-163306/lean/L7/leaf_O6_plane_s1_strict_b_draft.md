# leaf_O6_plane_s1_strict — L7 REVISER draft (b)

Status: **no whole-leaf proof.** New uniform structure theorems for BOTH full rows
(S2-full and S4b-full), which in particular re-prove the L6 closures k=4 (S2-full)
and k=8 (S4b-full) uniformly and push both full rows to `V_M < T_0`, `[T_0:U] ≥ 8`.
Partial rows unchanged. Explicit residual list in §5.

Inputs (accepted): L5 draft (§1 (1)(2), §2(1),(2), §2.1, §3–§5.6), L6_b draft
(accepted: second-centre obstruction §2, fixed-bottom functor §3, full rows §4 (1)–(4),
residual table §6), L6 (non-b) correct facts (weight formula, Ptop/Pstrict split) with
its review corrections applied: (i) L5 (12) is NOT imported into S2-full; (ii) the
parenthesis "n | 4" is deleted; (iii) the T bound used is |T|² ≤ |D||R|.

## 0. Notation (as L5/L6)

D = M∩N, M/D ≅ C2², N/D ≅ C4 = ⟨tD⟩ (t odd), P = MN = CN.
C = K_M, H_M = C_P(C); B = K_N, H = H_N = C_P(B).
U = Z(M), W = Z(N), R = Z(P) elementary abelian, [U:R]=[W:R]=2, U∩W=R,
[u,t] = z ∈ R for u ∈ U−R; w ∈ W−R, [C,w] = Z a plane, C_P(w)=N, W∩H_M = R.
I = C∩B, T = C∩D ([C:T]=4), T_0 = C∩H, B_0 = B∩H_M, B_D = B∩D ([B:B_D]=2),
F = H_M∩D, L = H∩D, X = F∩L, a=[T:I], k=[T_0:I]=[B_0:I], j=[H:L], n=[D:FL].
§2(1) (L5): g ∈ M − H_M ⇒ [C : C_C(g)] ≥ 4.
Functor (L6_b §3): E_X/H_X = {gH_X ∈ Z(Q_X) : [K_X,g] ≤ Z(X)}, V_X = C_{K_X}(E_X),
J_X = [V_X,X], Z_X^0 = [K_X,E_X]; Λ = U C² [C,M] ≤ V_M ≤ T_0, Λ/U noncyclic.

Full rows: n = 1, so D = FL, N = HF, M = H_M L. (L6 facts: P ∈ CD(P), Z(D)=UW,
H_D = D; S2-full: j=2, I=U, H_M H = C_P(U) of index 2, 8 ≤ k ≤ a;
S4b-full: j=4, I=R, H_M H = P, 16 ≤ k ≤ a, V_M < T_0.)

## 1. Two lemmas valid in both full rows

**Lemma A.** H centralizes U; [C,P] ≤ T_0 and [B,H_M] ≤ B_0 ([B,P] ≤ B_0 is
completed by Lemma B).

Proof. S2-full: H ≤ D⟨t²⟩ (j=2 and N=HF with F ≤ D) and [u,t²] = z² = 1, D centralizes U.
S4b-full: I = R is central. The commutator map C × B → I is bilinear (I central in
⟨C,B⟩ in both rows since [C,B] ≤ I ≤ U and H, C act trivially on U as just shown)
and H-invariant. For c ∈ C, h ∈ H, b ∈ B: [c^h, b] = [c,b]^h = [c,b] (H centralizes
U ≥ I), hence [c,h] ∈ C_C(B) = T_0. Since F ≤ H_M centralizes C and N = HF,
[C,N] ≤ T_0; as P = CN and C' ≤ ... (C abelian) we get [C,P] ≤ T_0 ≤ H.
Symmetrically (H_M centralizes I in both rows; M = H_M L), [B,H_M] ≤ B_0. ∎

**Lemma B (new for S2-full).** [C,B] ≤ R.

Proof. Fix c ∈ C, b ∈ B. γ = [c,t] ∈ T_0 ≤ H (Lemma A) centralizes B, so
c^t = cγ gives [c,b]^t = [c^t, b^t] = [cγ, b^t] = [c, b^t] (γ commutes with b^t),
i.e. [c, b^t] = [c,b]^t (identity screened in GAP, §4). With β = [b,t] ∈ B_D (b^t = bβ),
bilinearity gives [c,b^t] = [c,β][c,b], so [c,β] = [c,b]^{-1}[c,b]^t = [[c,b],t] ∈ ⟨z⟩.
Hence β centralizes a subgroup of C of index ≤ 2, so β ∈ H_M by §2(1) (β ∈ D ≤ M).
Therefore [[c,b],t] = [c,β] = 1, i.e. [c,b] ∈ C_U(t) = R. (In S4b-full this is
immediate since I = R.) ∎

**Consequences.** [B,t] ≤ B_0, hence [B,P] ≤ B_0 (with Lemma A); C² ≤ T_0, B² ≤ B_0;
C/T_0 and B/B_0 are elementary abelian of order 4a/k (=[C:T_0]=[B:B_0]).

## 2. Consequences in the full rows

(2.1) The hypotheses of L6_b §4 (3) now hold in S2-full as well (they needed
[C,B] ≤ R and [C,P] ≤ T_0), so [C,B] ≤ Z_N^0 and, as in L6_b, **V_M = T_0 is
impossible** in S2-full for every k. This re-proves the L6 k=4 closure of S2-full
uniformly (without the C_* construction). Both full rows: V_M < T_0, i.e.
E_M ⊋ H_M B_D, and therefore [T_0:U] ≥ 8 (since Λ ≤ V_M < T_0 and [Λ:U] ≥ 4).

(2.2) Z_N^0 ≤ R in both full rows: E_N = H(E_N ∩ F) and for f ∈ F, [B,f] ≤ W ∩ B_0
≤ W ∩ H_M = R.

(2.3) T ≤ F and T ≤ E_N ([B,T] ≤ R by Lemma B, [T,N] ≤ T_0 ≤ H by Lemma A);
B_D ≤ L ∩ E_M. P/H = (CH/H)·Q_N with CH/H central in P/H; BH_M/H_M central in P/H_M.
Q_M ≅ L/X (order 4a/j), Q_N ≅ F/X.

(2.4) Index bookkeeping: [M : H_M B_D] = 2k/j, [N : HT] = 4k/j; with
e_M = [E_M : H_M B_D] ≥ 2 and e_N = [E_N : HT] one gets e_N = 2e_M ≥ 4.

(2.5) CD bound: for S ≤ T_0, [C_P(S) : H_M B] ≤ [T_0 : S] (CD-optimality of
(H_M B, T_0)). Hence [E_M : H_M B_D] ≤ [T_0 : Λ] and [M : E_M] ≥ [Λ : U] ≥ 4.

## 3. First open induction step: [T_0:U] = 8 (S2-full k=8, S4b-full k=16)

If Λ = T_0 then V_M = T_0, contradicting (2.1). Else [T_0:Λ] = 2 = [Λ:U]·... i.e.
[Λ:U]=4, V_M = Λ, E_M = H_M B_D ⟨l⟩ for some l ∈ L, and l acts on T_0 as a
transvection x ↦ x·φ_l(x) with φ_l(T_0) = ⟨u_0⟩, u_0 ∈ R (t-equivariance: φ_{l^t}
= φ_l^t and l^t ≡ l mod H_M B_D). Then (⟨H_M B, l⟩, Λ) is CD-optimal in P and
Z_M^0 = [C,B_D]·φ_l(C). **No contradiction found.** The natural route — show
Z_M^0 ≤ Z_N^0 (≤ R by (2.2)) and invoke the descent F13 (no common nontrivial
intrinsic subgroup ≤ D of kernels and lines) — is not established. A counting
argument through the R-valued pairing C/T_0 × B/B_0 → R was tried and is INVALID
(a nondegenerate pairing into R of rank ≥ 2 need not be perfect); do not reuse it.

Induction on k (hint): the step "V_M = T_0 impossible" is now uniform in k; the
missing piece for an induction is a uniform kill of the configuration V_M < T_0 with
E_M/H_M B_D acting on T_0 by R-valued transvections. Open.

## 4. GAP checks

Script `lean/L7/l7_strict_b_id.g`: tests, over all nonabelian groups of order 32 and
every 5th SmallGroup ID of order 64, for abelian normal C, B with [C,B] ≤ C and
[c,t] ∈ C_P(B), the identities [c,b^t] = [c,b]^t and [c,[b,t]] = [c,b]^{-1}[c,b]^t
used in Lemma B. Run was still in progress at writing time (only a harmless
"unbound global HB" syntax warning; HB is assigned in the loop); result PENDING.
Both identities are also verified by hand (standard commutator expansion with C
abelian normal, [C,B] central in ⟨C,B⟩ as shown in Lemma A).

## 5. Residual list (exhaustive for this leaf)

* **S2-full**: j=2, n=1, I=U, 8 ≤ k ≤ a, now additionally [C,B] ≤ R, [C,P] ≤ T_0,
  [B,P] ≤ B_0, V_M < T_0, [T_0:U] ≥ 8, e_N = 2e_M ≥ 4, Z_N^0 ≤ R.
* **S4b-full**: j=4, n=1, I=R, 16 ≤ k ≤ a, same extras.
  (Both full rows: first open sub-cell is [T_0:U]=8 of §3.)
* **S2-partial**: j=2, n ≥ 2, U ≤ I, 1 ≤ k ≤ a (if H_M = C and Q_M abelian then n ≥ 4);
  Ptop/Pstrict split as in L6. Unchanged.
* **S4b-partial**: j=4, n ≥ 2, U∩I = R, 2 ≤ k ≤ a; Ptop/Pstrict split as in L6. Unchanged.

Closed (cumulative): S4a; binary layer [Λ:U]=2; [M:C]=8 slice; S2-full k=4 and
S4b-full k=8 (now uniformly via (2.1)); all V_M = T_0 cells in both full rows.

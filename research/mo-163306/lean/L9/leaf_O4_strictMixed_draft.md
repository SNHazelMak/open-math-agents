# L9 — leaf_O4_strictMixed: CLOSER attempt (uniform-proof direction)

**Verdict: NOT CLOSED.** No uniform argument was found that covers all five L7 residual cells.
This document certifies one repair: review gap **R2**, the §11 tail of the L7 draft (partial-row binary case).
It adds restrictions to residual cell 5 (binary sub-cell) but does not finish that cell.
Cells 1–4 are unchanged.

Notation and standing facts are those of L5 §1 and L7 §§1–11 (the summary is in CASETREE.md, leaf row O4.strictMixed).
The setting: (r,d)=(1,1), b=1, H_M N=P, s=1, m(P)=4m(D), j=4, e≥8, 4≤a≤e, minimum witness.
Objects:
- H=H_M, J=H_N, B=Z(H), C=Z(J).
- F=H∩D, L=J∩D, X=H∩J, T=B∩D, T_0=B∩J, I=B∩C.
- U=Z(M), W=Z(N), R=Z(P).

Standing facts used below:
- U∩I=R.
- Strict CD for (H,B) in M: for H<K≤M, |K|·|C_B(K)| < |H|·|B|.
- |B| = 4a|I| on the partial row (L7 §11: [B:T]=4 and [T:I]=a in the binary case a=k).

Nothing from the do-not-cite lists of CONTEXT.md is used.
Lemma FF (c5L8 H5) is **not** used.

## 1. The R2 gap

L7 §11 treats the partial binary case (4 ≤ a = k < e, [U[B,M]:U] = 2).
There Σ := U[B,P] = U + ⟨p,q,r_*⟩ has order 16|R|.
The draft's derivative table (17), for i ∈ L, reads:

    D_i p = c(i) y,   D_i q = c(i) z + e1(i) Zb0,   D_i r_* = c(i) z_* + e1(i) Zb1,

where c, e1 : L → F_2 are linear and D_1 := ker c ∩ ker e1 ⊇ X.
The draft concluded "|IΣ| = 8|I|, hence ..." without justification.
The review (R2) flagged this as unproved: the overlap Σ ∩ IU was not controlled.

## 2. Repair

**Lemma 2.1.** If c and e1 are linearly independent on L, or e1|_L = 0, then Σ ∩ IU = U.
Consequently |IΣ| = 16|I|.

*Proof.* IU is centralized by L, since L ≤ J centralizes C ⊇ I and L ≤ D ≤ M centralizes U.
So an element s = εp p + εq q + εr r_* (mod U) of Σ ∩ IU satisfies D_i s = 0 for all i ∈ L.
- **Independent case.** Choose i with (c,e1)(i) = (1,0) and i' with (c,e1)(i') = (0,1).
  Then εp y + εq z + εr z_* = 0. Since y, z, z_* are independent (L5 §4), εp = εq = εr = 0.
- **e1|_L = 0.** Only the first equation is available, and it already gives εp = εq = εr = 0.

Hence Σ ∩ IU = U. Then Σ ∩ I ≤ U ∩ I = R, so |IΣ| = |I||Σ|/|Σ∩I| = |I|·16|R|/|R| = 16|I|. ∎

(A brute-force check over all Zb0, Zb1 ∈ F_2^4, script `r2check.py`, confirms the linear algebra: 0 failures.)

**Lemma 2.2.** c|_L ≠ 0 and e1|_L = c|_L.

*Proof.* c|_L ≠ 0 is inherited (L7 §11, residual hypothesis).

Put K := H·(D_1 ∩ L). Then K centralizes IΣ:
- H centralizes B ⊇ I and B ⊇ [B,P], and H ≤ M centralizes U.
- D_1 ∩ L centralizes I, U and ⟨p,q,r_*⟩ mod nothing, by the definition of D_1 and (17).

Since L ∩ H = X ≤ D_1, we have [K:H] = [D_1∩L : X] = [L:X]/[L:D_1∩L].
[L:X] = a, because the row is a = [F:X] and |L| = |F| on this branch (L7 §11).

- **Independent case.** [K:H] = a/4. Strict CD, with C_B(K) ⊇ IΣ, gives
  (a/4)·|IΣ| < |B| = 4a|I|, i.e. |IΣ| < 16|I|.
  This contradicts Lemma 2.1 when a/4 ≥ 1 and IΣ ≤ B.
  For a = 4, [K:H] = 1 and strict CD is vacuous.
  However the independent case needs [L:D_1∩L] = 4 ≤ a = [L:X], so a = 4 forces D_1∩L = X.
  Using C_B(L) = IU does not help, because L does not centralize Σ (D_i p = c(i)y ≠ 0).
  The bound |IΣ| ≤ |T| = 4|I| would finish it, but only if Σ ≤ T, and I could not certify that.
  **So sub-subcase 5b-i (a = 4, c and e1 independent on L) stays OPEN.**
- **e1|_L = 0.** [K:H] = a/2 ≥ 2, and (a/2)·16|I| < 4a|I| fails (8a ≥ 4a). Contradiction.

So, outside 5b-i, c and e1 are dependent and e1 ≠ 0 on L. Since c ≠ 0, this gives e1|_L = c|_L. ∎

**Corollary 2.3.** With e1|_L = c|_L:
- [K:H] = a/2, so strict CD gives |IΣ| < 8|I|, i.e. |IΣ| ≤ 4|I|.
- [Σ : Σ∩IU] = 2 and p ∉ IU.
- q + εp and r_* + δp lie in IU for some ε, δ ∈ F_2.

Hence, from D_i(q+εp) = 0 = D_i(r_*+δp) for c(i) = e1(i) = 1:

    Zb0 = z + ε y,    Zb1 = z_* + δ y.

(The brute-force check confirms: in every case where the fixed space is a hyperplane missing p, these two identities hold.)

Further restrictions:
- **c, e1 independent on D.** Otherwise q+εp is centralized by D, and by B (being in B·U), so it lies in Z(M) = U, contradicting the independence of q mod U.
- **ε = 1.** L5 §5 item 3: Δ and Δ+Z are injective on the plane B/T.
  With ε = 0, Zb0 = z, and (Δ+Z)b0 = Δb0 + z. Expanding via q = i'+u' gives a zero on b0, so a nonzero kernel. Excluded.
- **δ = 0** after replacing b1 by b1 + b0 (this preserves (17), with Zb1 ↦ Zb1 + Zb0).

**Status of the binary sub-cell after the repair.** The configuration that remains is:
- a = k < e, [I:R] ≥ 2e/a;
- (17) with e1|_L = c|_L ≠ 0, c and e1 independent on D, Zb0 = z + y, Zb1 = z_*;
- r_* ≡ u (mod I) with u ∈ U∖R forced by (Δ+Z)b1 = αu ≠ 0.

I could not reach a contradiction. The remaining freedom is the U-part u and the action of D∖(F L) on I.
The natural next tool is ambient strict CD in N for (J,C), applied to K' = J·(D_1).
That requires |C_C(K')| to be computed, which needs the action of D_1 ∖ L on C/C_0, and this is not determined by (17).

## 3. Cells 1–4 (uniform attempts, none succeeded)

- **Lemma X (T5): exp(Q)^2 ≤ 2[V:C_V(Q)]** with Q = L/X acting on V = B/I or V = Σ/U.
  In cells 1–3, [V:C_V(Q)] is at least a/2 by strict CD, while exp(L/X) ≤ e/… is not bounded below by the residual hypotheses.
  "M/H not elementary" gives exp(M/H) ≥ 4, i.e. exp(Q)^2 ≥ 16.
  This is compatible with [V:C_V] ≥ 8, which holds once a > 8.
  So there is no contradiction.
- **Lemma C counting (T2)** on the V-cells: the counts of L7 §13 are already sharp; no new inequality was obtained.
- **Cell 4 (fullLarge, [U[B,M]:U] ≥ 4):** the fourth-term test needs a second independent binary witness, which is not available.

## 4. Residual-cell table

| L7 residual cell | L9 closure |
|---|---|
| 1. fullEight (0,0), a>8, M/H non-elementary, V = U/R | OPEN |
| 2. same, V oblique line (§16, (21)) | OPEN |
| 3. same, V plane ⊇ U/R projecting to a line in E | OPEN |
| 4. fullLarge (a=e, k≥16), [U[B,M]:U] ≥ 4 | OPEN |
| 5a. partial, [U[B,M]:U] ≥ 4 | OPEN |
| 5b-i. partial binary, a=4, c,e1 independent on L | OPEN (strict CD vacuous; needs Σ ≤ T) |
| 5b. partial binary ((16),(17), c|_L≠0), other cases | R2 gap REPAIRED (Lemmas 2.1–2.2). Restricted to e1|_L=c|_L, ε=1, δ=0, Zb0=z+y, Zb1=z_*, u∉R. Still OPEN |

**Whole leaf: not closed.**

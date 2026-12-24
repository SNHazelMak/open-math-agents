# Review (L7, adversarial verifier): leaf_O4_strictEven_fullLarge

Draft: `lean/L7/leaf_O4_strictEven_fullLarge_draft.md`.
Starting point: the residual rows accepted in the L6 reviews (L6a: S_I^=, S_I^≠, S_II′; L6b: Rows I–IV).

**Verdict: accept as a split.** The leaf is **not** closed. The draft says
so itself (§7 leaves rows I, II, III, IVa and IVb open). Every sub-cell closure
it claims is proved, and every new constraint on the open rows is justified.
None of the cited facts is on a do-not-cite list.

## 1. Mechanical screen

I reran all four GAP scripts with GAP 4.16.1. The outputs are in `lean/L7/_results/rev_fullLarge_*.out`.

| Script | Rerun output | Draft §8 | Status |
|---|---|---|---|
| `fullLarge_words.g` | `[11226, 88596, 4498, 10194, 77976, 5227, 21723, 63520]` | 7,652 / 59,400 / 3,118 / … | No failure. The counts differ only because of the CPU cutoff (this rerun got further). |
| `fullLarge_mates.g` | `[92, 6, 0, 38, 24, 2362, 1675, 1496, 0]` | 92 pairs, 6 equal-order, 2,362 subsets, 1,496 full span | Matches the draft. The failure counters (positions 3 and 9) are 0. |
| `fullLarge_cubes.g` | `[9344, 6566, 5180, 182, 30, 78]`; labels `[225, 144, 12]` | Same | Matches the draft. |
| `fullLarge_flag.g` | `(4096,3,8,32,16)`; controls `(2,2),(4,1)`; length `[3111,1439,565]` | Same | Matches the draft. |

The outputs contain no `Error`, `brk` or failed assertion.

I also tried an independent verbal-cover sampler over orders 32–128. It did
not finish within my time budget, so I stopped it (it was my own shell) and
deleted it. It is not used in this review.

These GAP runs are local consistency checks only. They support the identities
used, and nothing in the verdict depends on them.

## 2. Step-by-step audit

**§2 (setting, class split).** The claim that p=c−1 requires c≥4 is correct.
If x∈Z_2(N) is odd, then x²∈W≤D, which is a contradiction. The equal/distinct
dichotomy and the last-line subgroups are correctly set up from L6b.

**§3 (15) word growth.** Correct. For n∈N and b∈B, w(nb) is w(n) multiplied by
single-coordinate corrections. Each correction lies in the verbal subgroup of a
line. So equality on one line forces equality on all lines, which gives W(M)=W(N)
and hence descent.

**§3 (16).** Both directions are correct. The factor expansion uses normal
factors, and (nx)^q = n^q·(norm).

**§3 (17).** Correct. We have L_r ≤ HC = C_P(T_0), and X_r ≤ T_0 for r≥3. The
remark that 2B≤U is also correct.

**§4 (bad mates).** "Isomorphism carrying K to K" is an equivalence relation on
lines. There are at least two classes, because otherwise K=γ_c(M)=γ_c(N) and we
get descent. Properties 1–3 are correct:

- W≤C, because the CD bottom contains the centre.
- J and C are intrinsic in the lines.
- The Z_{c−1} inclusions follow from the upper-central supplement identity.
- [y,F]=1 gives K_D≤K*, which contradicts rows I and II.
- In row III, K=K_DY and φ(Y)=Y.
- In row IV, y∈uwR requires z=z_v.

**§4 (18).** Correct. In a left-normed commutator with entries from both F and B,
those terms vanish. The replacement b_v→b_v f_0 works, x∈Z_{c−1}(N) kills the
terms involving f_0 alone, and multilinearity holds in class c.

*Minor.* The character-space lemma "e=d" uses [C:W]=2[N:J], but I could not
find that equality in the accepted files; CD gives only [C:W]≥2[N:J]. The lemma
is not load-bearing, because (19) needs only d≥e, and independent characters
give that. The lemma should be weakened to the inequality or given a citation.

**§5 (20): r_R≥3 in rows I–III.** Correct.

- By rank, S_v=⟨R,u,w,y⟩.
- The labels are z, z_v and d, with d common to all lines. The class counts are 3/4/7.
- If the counts are equal, then z,d∉Z.
- If z=d, then wR is unique, so N is intrinsic and we get descent.
- If z≠d, then uR is the unique liftable class. So E_v=C_{G_v}(u) is intrinsic, and
  - in rows I–II, γ_c(E_v)=K;
  - in row III, γ_c(E_v)[G_v,_{c−1}J]=K_DA_vY=K.

  Both give a contradiction.

**§5: extension to row IV (K_M=K_N, r_R=2).** The z=d cell closes as above. In
the z≠d cell, the a_v are equal because γ_c(E_v)=K_DA_v is intrinsic. They are
greater than one because K is generated over K_D by the A_v, and K_M>K_D. The
strict inequality K_DA_vY<K transfers to every line by orders. So every image of
A_v in K/K_DY is proper, and these images generate K/K_DY≠1. Hence
[K:K_DY]≥4. This is a correct residual constraint.

**§5 (20a): r_R≤r_N≤log₂a−ℓ+4.** Correct.

- E=T_0/U is elementary of order k=2^m. This uses [T_0:U]=k (draft line 47; L6b line 32) and L6b §7.
- The upper annihilator chain above E^L has s strict steps, so |E^L|≤2^{m−s+1}.
- We have s≥ℓ−2.
- The extra index is at most 2a/k, by L3 §3 and [T:T_0]=a/k.
- Adding the logarithms gives the bound.

The consequences in the extremal case a=k, ℓ=m+1 follow.

**§5: the a=k test in row IV.** The case y_0∉C_0 closes correctly. Two injective
maps can hit d at most twice, and in row IV the third line is supplied by
intrinsic rank. The case y_0∈C_0 leaves only a residual constraint, namely that
N/J has a C2 direct factor. The argument there in fact forces α=0, i.e.
y∈y_1R, which is a harmless simplification.

**§6 (21): power cut.** Correct.

- The norm is 4+6β+4β²+β³=0.
- G_v^4=N^4, so N^4=1 by (15).
- (16) gives (N′)²=1.
- [x²,g]=[x,g]².

**§6, c=3 and K_D=1.**

- [T,t]≤R is L6b §7.4 (accepted), and [T,L]≤J′≤R is L6b §7.6.
- Hence γ_3(P)≤R, so P has class 3. This closes the class-4 sub-cell.
- (21) then applies, because B²≤U gives an exterior b with b²∈R.

(22) is consistent with L6b and with the GAP flag model. It is used only as a
residual constraint.

**§6 (23).** Correct.

- d∈{2,4}.
- (FJ)′=D′f(Z), and [t²,N]=f(Z) by L6b §7.3.
- H_0≥H≥B, so H_0′ meets p_*U, whereas D_0′≤U. This gives the lower bound 2.
- So D_0′=D′ forces d=2, and the D_0′=D′, d=4 cell is excluded.

**§7 (table).** The table is exhaustive, given the L6b class bound and the
alternatives on K_M, K_D, A_ℓ and Y. The draft correctly states that the
replacement test is not an existence claim.

**Citations.** The draft cites L3 §§2, 3, 7; L4b §1; L5 A0/Γ/Γ_J; L6b
(§§4, 7.3, 7.4, 7.6, all accepted); and CASETREE F4/F13. All of these are
accepted. It avoids L3 §9 and the unverified r12/r13 items, so nothing on a
do-not-cite list is used.

## 3. Closed sub-cells (verified)

1. Rows I–III (and S_I^=, S_I^≠, S_II′ wherever they coincide with these rows) when r_R≤2.
2. Row IV with K_M=K_N and r_R=2, in the cell z=d.
3. Row IV with K_M=K_N, a=k and r_R=2, in the cell y_0∉C_0.
4. c=3, K_D=1 with P of class 4.
5. c=3, K_D=1 with D_0′=D′ and d=4.

## 4. Residual (open) rows

These are as in draft §7, together with the constraints verified above:

- **I.** c=ℓ+1, p=ℓ, K_M=K_N=K_D≠1, P of class c, common bad mates, r_R≥3, V_v*<K_D on all lines, parity.
- **II.** c=ℓ, K_M=K_N=K_D, p∈{c−1,c}, common, r_R≥3, V_v*<K_D, parity.
- **III.** c=ℓ, p=c, K_M>K_D≠1, A_ℓ≤Y, K_M=K_N, common, r_R≥3, K_D⊄V_v*Y, parity.
- **IVa.** c=ℓ, p=c, K_M>K_D, A_ℓ⊄Y, no silent lift, K_M=K_N, r_R≥2. When r_R=2: z≠d, all a_v equal and >1, [K:K_DY]≥4, and if a=k then y_0∈C_0.
- **IVb.** As IVa but with K_M≠K_N. When c=3 and K_D=1: class 3, the power cut (21), (22), and (23) with d=2 whenever D_0′=D′.

All rows also carry the following constraints:

- (20a), r_R≤r_N≤log₂a−ℓ+4;
- the two-liftable/two-nonliftable orbit-two character tests in rows I–III.

## 5. Required minor repairs (non-blocking)

- Weaken the e=d lemma to d≥e, or give a citation for [C:W]=2[N:J].
- Cite [T_0:U]=k (L6b) explicitly in the proof of (20a).

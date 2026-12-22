# Referee report: H4 (crossed central covers / simultaneous cocycle restrictions)

Referee role: adversarial and from a different model family. All referee scripts and outputs are in `referee\`.

## 1. Mechanical screen

| Check | Command or script | Result |
|---|---|---|
| Evaluator, `cand_cross.g` | `evolve\evaluate.ps1` | score **19** (|P|=2048, |N'|<=8), matching the report (`referee\eval_cross.out`) |
| Evaluator, `cand_stem.g` | `evolve\evaluate.ps1` | score **85** (|P|=4096, MN match 1, G match 0.667), matching the report (`referee\eval_stem.out`) |
| `gen1\sections.g`, `gen1\pairsections.g` | rerun | The four controls (r8 128_1621, 256_53064, 256_53089, r7 F1 1617) give NONE. All three SG(128,696) pairs have a common cover. In g9_A1, 2 of 3 pairs give NONE. This matches the report. |
| `cross.g`, `stemcheck.g` | rerun | Both reproduce the stated invariants, which distinguish the three overgroups (C^2 orders [8,4,8] and [16,8,16]). |
| `check.g` (saturation / pushout rebuild) | rerun | Passes at orders 16 through 512 with no failure. |
| `survey.g` | rerun | Output matches the report. |
| Parent certificate (author pipeline) | `referee\rerun_cert.g` recomputes the parents without overwriting `parents.dat` | The fresh parents equal the stored `parents.dat` (1209 markings, 32 groups of order 128, none below 128). The class totals are 795 no stem, 392 derived squares, 16 all R and 6 two proper images. The script prints **CERT OK** and the assert passes. |
| Parent certificate (independent) | `referee\indep_cert.g`: markings come from GQuotients. The universal elementary central extension is built as the p-covering group F/[R,F]R^2 via EpimorphismPGroup, with no TwoCohomology. Subspaces are recomputed. | Orders 16, 32 and 64 give **0 markings**, which agrees with the author. At order 128 the 14-minute limit was reached after 3 groups. Their classes agree exactly: SG(128,696) has 6 two-proper-images markings, and SG(128,698) and SG(128,699) each have 8 derived-squares markings. No "J=1 WITNESS?" or unresolved case appeared. This is a partial independent confirmation. |
| Gluing logs (H4.5) | rerun of `gluecheck.g` over rows 1-262 and 263-2006 | Rows 1-262 give 109 descent, 18 unequal, 135 open. Rows 263-2006 give 1248 empty, 288 unequal, 208 open. In total **343 open**, which is reproduced. |

## 2. Claim-by-claim review

### H4.1: common-cover criterion and all-depth stem test. **accept**
The fiber-product criterion is a Goursat-type statement and is standard. The orders are equal, and the natural map to U x_R W is injective because the two central kernels intersect trivially.

The stem restriction test, f(S_W(U)) = (W(U) ∩ J)L/L, holds for verbal W.
- Surjectivity uses C <= (P/L)'. A non-stem C2 would split off a pushout, which contradicts C <= (P/L)'.
- Verbal subgroups commute with epimorphisms, and pi^{-1}(C) = A.
- The saturation argument is correct, and `check.g` confirms it mechanically through order 512.

The lemma is correct but mostly a standard tool. Its value lies in how it is used in H4.2.

### H4.2: |N/N'| >= 32, hence |P| >= 2048. **accept**
The reduction holds up.
- Q = P/N' (equivalently the marked quotient by the common derived data) has order 4br. If r > 1, then b >= 8r, since [F̄, t̄] = F̄ is impossible in a 2-group. Hence |Q| <= 128.
- The abelianizations of all five subgroups pass to the quotient.
- The skips for abelian Q and for |Q'| = r are justified.
- MN = P is used correctly, and the J = 1 case is covered by the order <= 128 search.

All four certificate classes are sound obstructions:
- no stem;
- derived squares (Φ(Y') data differ);
- all R;
- two proper images (checked by hand as GF(2) linear algebra).

The computation was reproduced exactly by rerunning the pipeline (fresh parents equal stored ones, CERT OK, totals 795/392/16/6). It was partially reproduced by independent code that avoids TwoCohomology, which agrees on all orders below 128 and on the first three groups of order 128.

Combined with |N'| >= 16 from CONTEXT, this gives |P| >= 16·32·4 = 2048. This is new relative to CONTEXT, which only has |P| >= 1024. The bound is modest but rigorous, modulo the trust placed in the GAP computation.

### H4.3: central elementary J of index 2 in both derived kernels is impossible. **major**
Steps 1-3 check out. These include:
- I(M) = I(N) = J and K_v > J;
- the [D,M] ⊄ J branch;
- D_* = E⟨t^2⟩ with φ(D) = D_*, and D = E·Z(D);
- the computation of Z(G_u/K_u) and w_u ∈ E_0.

**Step 4 has a gap.** The three orders |B + ⟨n w_u⟩ + ⟨ℓ_u⟩| are equal, with n w_y = 0 and n w_x, n w_xy ∉ B. These facts only give:
- ℓ_y ∉ B;
- ℓ_x ∈ B + ⟨n w_x⟩, i.e. ℓ_x ≡ 0 **or** n w_x (mod B);
- ℓ_xy ≡ 0 **or** n w_xy (mod B).

The report asserts ℓ_x ≡ n w_x and ℓ_xy ≡ n w_xy ("each n w_u has order at most two modulo B, so necessarily …"). That does not follow.

The cases where exactly one of ℓ_x, ℓ_xy lies in B are not handled. For example, take ℓ_xy ∈ B and ℓ_x ≡ n w_x. This is consistent with ℓ_y ∉ B. The x / xy symmetry t → td removes only one of the two mixed cases, so one case remains.

Consequently the conclusions n = 1, e_x ≡ x^2 and e_y ≡ h (mod D^2 J) are unproved, and step 5 depends on them. The extension "regardless of exponent" reduces its class-≥3 part to this elementary case and inherits the gap. To fix it, the mixed case needs a separate argument, for instance a second invariant at the 2n-power threshold of G_u/K_u, or the involution count of step 5 carried out without n = 1.

### H4.4: no witness whose kernels have nilpotency class <= 2. **minor**
Checked line by line. The argument appears correct:
- exp H = exp F >= 4 via round 4.
- J is central, U <= Z(D), [H,P] <= J has exponent dividing 4, and [F,P] is elementary.
- [X,D] <= J[2] follows from the three-subgroups lemma.
- The γ3 and γ4 exponent bounds hold.
- The eighth-power map is a homomorphism by Hall–Petrescu, because exp X = 4 and the class is at most 4.

Choice of involutions g_i and the related identities:
- c_i = a_i q^ε, b^g = b^{-1} and [c,u] = c^{-2} q^ε hold, with c^4 = 1.
- [t^4, u_j] = q_j, and u_i^2 = t^4 b^{-1} a^{-2} gives h^2 = q_j [b_i, u_j].
- Exponent >= 8 is excluded by k-power descent.
- q ≠ 0 is excluded by symmetric polarization and the descent A_i^2 ∩ Z(G_i) = F^2.

The final branches:
- Radical-index branch: L(M) = L(D)⟨u_x, u_y⟩, and every index-2 K ≅ N has (K')^2 = F^2. So F^2 is respected and descent applies.
- Eighth-power-kernel branch: the fourth-root counts are 4m versus 2m.

The exposition is terse in places, especially the bilinearity of (i,j) ↦ [b_i, u_j] and the (ab)^4 expansion, but no step is wrong. This is new: CONTEXT only excludes class(M) <= 2 when M' is elementary abelian (round 4). It is pending a cleaner write-up.

### H4.5: 343 of 2,006 marked gluing orbits unresolved. **minor**
The logs were reproduced (343 open, 1248 empty, 306 unequal, 109 descent). The "unequal" and "descent" tests are of the same logical type as the certificate tests. This is an incomplete search, not a theorem, so it yields no bound.

### H4.6: candidates score 19 and 85, and both fail the three-way overgroup comparison. **accept**
Both scores were reproduced. `cross.g` and `stemcheck.g` confirm that the three overgroups are non-isomorphic (C^2 sizes [8,4,8] and [16,8,16], and involution counts [192,320,192]). This is a correct dead-end report.

## 3. Overall
The best new nontrivial claim is H4.2: a reproduced computer certificate giving |N/N'| >= 32 and |P| >= 2048. H4.4 (class <= 2 kernels impossible) is also a good, new structural result with minor presentation issues. H4.3 has a genuine gap in step 4. The construction direction produced no witness: the best candidate scored 85. That is numerically above the r7 plateau of 77.5, but it is still a non-witness, because the three overgroups are provably pairwise non-isomorphic.

**Overall verdict: accept.**

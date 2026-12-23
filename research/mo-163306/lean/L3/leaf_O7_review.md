# Review of `L3/leaf_O7_draft.md` (leaf_O7, order-free split)

**Verdict: MINOR.** The leaf is not closed. The draft says so. The six cells it marks CLOSED are proved, order-free, and do not use a do-not-cite fact. Do not encode the draft as written: §3 applies N1 to an index-2 subgroup that need not lie in 𝒞(P), R3 is mislabeled, N2 is stated wider than its proof, and the printed IIa cell still contains the closed cell n=2.

## 0. Mechanical screen

* `leaf_O7_cd.g` (GAP 4.16.1, `-q -b --quitonbreak`) matches the draft's table on the recorded prefix: order 16 `[14, 27, 27]`, order 32 `[51, 284, 624]`, order 64 capped `[195, 928, 1536]`, no assertion failures. A longer order-64 prefix, `[199, 1006, 1754]`, also finished with no failures. The cap, not the lemma, explains the difference. These runs test N1 only on genuine CD members.
* `leaf_O7_extra.g` separates the hypothesis. On `SmallGroup(32,18)` an index-2 subgroup H has weight 32 against `m(G)=256`, while `m(H)=64 > |H||Z(H)|=32`, and a member of 𝒞(H) fails to attain `m(G)`. The same search found 22 such index-2 non-members of order 32. So N1's membership hypothesis is necessary. On `C4×C2×C2`, with `w` an independent central involution, `[C×⟨w⟩, N]=[C,N]` and `(C×⟨w⟩)²=C²`.
* No small group realises the leaf. The scripts test the local lemmas only.

## 1. What may be encoded

The split is exhaustive after one scope repair (below). Closed cells, all under `leaf_O7` and with no order bound:

| Cell | Condition | Status |
|---|---|---|
| O7.II.c1 | a=2, b₀=2, p=1 | proved |
| O7.II.c2 | a=2, b₀=2, p=2, n=4 | proved |
| O7.II.c3 | a=2, p=1, q₀=4, D/F cyclic | proved |
| O7.II.c4 | a=2, p=1, q₀=4, n=1, D/F≅C₂² | proved |
| O7.II.c5 | a=2, p=1, q₀=8, n=1, b₀=4, \|R\|=8 | proved |
| O7.II.n2 | a=2, n=2 | proved |

These are the L2 arguments the L2 review already checked, restricted to parameter cells that do not need `|P|≤8192`. c1–c4 have no order hypothesis. c5 carries `|R|=8` in the branch label; that is the hypothesis the L2 last-row squeeze uses, not an external bound. r11's conditional `|P|≥8192` is not cited.

Open residuals, and they really are open: O7.I.λ2, O7.I.λ4, O7.IIa, O7.IIb-1, O7.IIb-2, O7.IIb-3. N1, N2, and the sub-witness paragraph close none of them.

## 2. Step-by-step

### N1

The proof is correct and self-contained. It does not cite Brewster–Wilcox.

* `C_H(A)·C_G(H) ⊆ C_G(A)`, and the intersection is `Z(H)`. The product formula is a count of a subset, so the product need not be a subgroup.
* `m_G(A) ≥ m_H(A)·|C_G(H)|/|Z(H)|`. Membership of A in 𝒞(H) and `m(H) ≥ |H||Z(H)|` give `m_G(A) ≥ m(G)`.
* Equality throughout yields `A ∈ 𝒞(G)` and `m(H)=|H||Z(H)|`, so H is the top of 𝒞(H).

Do not drop `H ∈ 𝒞(G)`. The extra screen is a counterexample.

### N2

Correct for pure commutator iterates and for pure squares. `h_i ∈ H_{G_i} ≤ L = C_P(C)`, `K_N = C×⟨w⟩` with `w ∈ Ω₁` central in N, and `C ⊴ P`, so `h_i` kills every later commutator iterate, and `K_N² = C²`. The GAP model agrees.

The claim for an arbitrary mixed square-and-commutator rule is wider than this proof. Narrow the statement before encoding. The consequence `|[K,D]| = |[C,N]|` with the two subgroups unequal is a constraint, not a contradiction. The draft correctly does not claim that this removes `|R|=8` from c5. N2 is not used in any closed cell.

### Case I, §3

* `(K,U)` has weight `2m`, with `K = MΦ(P)` and `C_P(K)=U`, is right in Case I: U centralises M and `t²` because `[u,t]=z ∈ R = Z(P)`, and `C_P(M) ≤ C_P(D) = Z(D) ≤ M`, so `C_P(M)=Z(M)=U`. The draft asserts `C_P(K)=U` rather than writing this. It is true, but it is not N1.
* **False as printed.** "By N1, `H_K=K`, `m(K)=2m` and `𝒞(K) ⊆ 𝒞(P)`" has no λ hypothesis. `|K||C_P(K)|=2m`. That equals `m(P)` only if λ=2. If λ=4 then `m(P)=4m`, so `K ∉ 𝒞(P)` and N1 does not apply. The extra screen is the same failure mode: an index-2 non-member need not inherit. Condition the bullet on λ=2. It closes nothing either way.
* The `[Z(D):S]=2` bullet is a correct use of N1: D attains m in both M and N, so `D ∈ 𝒞(M)∩𝒞(N)` and then `𝒞(D)` sits in both lattices. `H_D=D` is already R2, not a new closure. Case I remains open at both λ=2 and λ=4.

### Closed cells

Each rests on L2 text the L2 review verified, plus repairs that do not punch a hole.

* **c1.** Direct γ₃ contradiction at a=2, b₀=2, p=1. Uses `Φ(F)∩Z=1`, which L2 already proves by the `z_v` descent. The false leap was `Φ(F)≤R`, and c1 does not use that leap.
* **c2.** Both j=2 and j=4 at a=2, b₀=2, p=2, n=4. No order bound.
* **c3.** Operator count: `dim B³T ≤ 1` against the plane Z, for cyclic D/F.
* **c4.** p=1 makes K elementary, `d² ∈ F`, and K, w, d fix the commutators, so `[K,d]≤U`. Then class(M)≤2 with M′≤U elementary, excluded by r4. r4 is proved in CONTEXT and is not on a do-not-cite list.
* **c5.** This is L2's last row, with `|R|=8` essential to the squeeze ("order at most `|R|=8`, intersection is Z"). `dim T/R=3` follows from b₀=4, p=1 and `[U:R]=2`; `|U|=16` is the same hypothesis. Q of order 8 is handled for C8, Q8, D8, C4×C2, and the elementary case. The Q8 exclusion is valid: `Λ/⟨w̄⟩≅Q` contains the plane `Q/⟨w̄⟩`. The last step is ordinary common-γ₃ descent (Lemma 10), not single-iso descent.
* **n2.** `H/Z(H)≅C₂` is impossible. This is global for a=2, not only Case II. It is the standard fact the L2 review already recorded.

### Exhaustiveness

a∈{1,2}. a=1 is exactly the two open λ cells. a=2 forces λ=δ=4, b₀≥2, q₀ a 2-power with `4≤q₀≤2b₀`, n≥p², and n≠2. p=1 forces j=2 and elementary bottoms. Groups of order 4 are C4 or C₂², so "D/F not cyclic" at q₀=4 is C₂².

Closed/closed overlap of c1 with c4 is harmless. **Open/closed overlap:** IIa as printed does not exclude n=2. Dispatch n2 first, and exclude n=2 from IIa when encoding. With that exclusion, the complement of the closed cells is exactly the six open residuals.

### Citations and repairs

Citable inputs actually used: c2 H2.5, c3 H8.3, c4 H2.1, r4, Lemma 10, Lemma A. Not used, and still do-not-cite: H4.3, H1.4, H8.4, CJ1, C8, the r12 printed lemmas, Remark 9.1, lift-independence of raw squares, unconditional class-3 power descent.

Local repairs, none of which reopens a closed cell:

1. Condition the §3 N1 corollary on λ=2. Do not encode the unconditional sentence.
2. R3 is the Case I λ=4 typo ("is **not** central"), not a last-row repair. Do not cite R3 for c5.
3. R4's descent sketch is not the proof of `Φ(F)∩Z=1`. That intersection is already in L2. The false statement remains `Φ(F)≤R`.
4. Narrow N2 to pure iterates and pure squares.
5. Exclude n=2 from IIa.
6. §5 overstates the Lean debt. c1–c4 finish by direct arguments; c5 finishes by common-rule descent. Intermediate L2 steps do use one isomorphism f with f(J)=J. That is mathematically valid and is not the skeleton's `descent`. It is a formalization note, not a gap in the closures.
7. The sub-witness paragraph is a failed attempt. "Equivalent to the already-known p≥2" is unused and should not be encoded as a theorem. p=1 already forces j=2, so the j=4 discussion cannot close IIa.

## 3. Net

Usable order-free split. Six cells close. Six residuals stay open. Not accept: the writeup contains one false unconditional application of N1, and the scope slips above must be repaired before the split is copied into the skeleton.

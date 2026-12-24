# L7 adversarial review — leaf_O7 (Branch 1₁, b=2, Common, s=1)

Draft: `lean/L7/leaf_O7_draft.md` (≈1400 lines). Reviewer: L7 verifier.

## Verdict: **minor**

All of the draft's claimed sub-branch closures hold, with **one repairable gap**: in §4b, the i=0 bullet uses p_* ∈ R without justification. The repair is given below and fits in a few lines. Several small elisions are listed in §B; none affects correctness. The leaf as a whole is **not** closed: four residual sub-branches remain open (§D). So the verdict is "minor", not "accept".

---

## A. Mechanical screen

All three scripts were rerun with GAP 4.16.1.

| script | rerun cwd | result |
|---|---|---|
| `leaf_O7_shift.g` | research/mo-163306 | Matches the saved `.out` at orders 16, 32 and 64. At order 128 the enumeration counts differ (e.g. breadth-1 count 1985 vs 1679), because the script stops at a CPU-time cap (`Runtime()`), so the number of groups visited depends on the machine. No failure lines. |
| `leaf_O7_colours.g` | research/mo-163306 | Identical to the saved output. No failures. |
| `leaf_O7_CD.g` | **must** be run from `research/mo-163306` | Run from `lean/L7` it fails, because it `Read`s `cosci/c4/test1/lib.g` by a relative path. This is a documentation defect, not a mathematical one. Rerun from the correct cwd: orders 16 and 32 match exactly (`[3,12,0,0,0]` and `[22,112,9,3,3]`). Orders 64 and 128 are truncated by the Runtime cap (`[62,616,36,6,6]` vs saved `[68,760,46,6,6]`; `[28,592,26,0,0]` vs `[31,712,29,0,0]`). The invariant checked, "identical characters ⇒ three values", holds in every visited case. No failures. |

The screens are consistent with the claims in §6 of the draft. They are only screens; the closures rest on the written proofs, which were checked line by line (§B).

Fix requested: add a cwd note (or an absolute-path `Read`) to `leaf_O7_CD.g`.

---

## B. Section-by-section audit

**§1 (reductions).** Consistent with the accepted L2/L5/L6 reductions and the L5/L6 reviews. OK.

**§2 (|I₂(M)| > 4|U|, hence e=2 is impossible).** VERIFIED. The count is correct and covers every e=2 configuration. It therefore closes **O7.I.low.A** and **O7.I.low.C**, which were the L6 residuals; indeed it closes all of e=2, so the L6 low-level split becomes moot.

**§3 (claim (1); the marking of 𝒫(X); e=3 ⇒ E(M) ≤ D with elementary abelian layers, in either case).**
- VERIFIED.
- Citations: c4/test2 Lemma 1, applied with ambient P₀, base N₂, central U and trivial error term, together with B(P₀)=U from r3 Prop E. Both are proved items in CONTEXT.md.

**§4 (z∈Z ⇒ h≥3; e=h=3 is impossible; e=3 ⇒ h≤2 and, in Case I, z∉Z).** VERIFIED.

**§4a (e=3, h=2).** VERIFIED.

**§4b (e=3, h=1, r=[x,t]∈R).** One gap, which is repairable.
- *Gap.* The i=0 bullet asserts "[a,t] ∈ uR since a ∉ ℬ". This needs [a,D] ≤ W, i.e. p_* := f⁻¹(r) ∈ R, and that is not shown. A priori p_* ∈ uR is possible.
- *Repair.* Suppose p_* ∈ uR.
  - Since a^t ∈ aU, the subgroup [a,M] = ⟨c, p_*⟩ is t-invariant. So p_*^t = p_* z, and therefore z ∈ ⟨c,p_*⟩ ∩ R = ⟨c⟩. Hence c = z, and f swaps z and l.
  - If l ∈ Y, then c = z ∈ Z, contradicting z ∉ Z (proved in §4 for e=3). So l ∉ Y.
  - Then ⟨l⟩ is intrinsic via the x / xu detection used earlier in §4b, ⟨l,z⟩ is f-invariant and intrinsic, and r2 descent closes the case exactly as in the draft's other bullets.
- With this inserted, the rest of §4b is correct (checked).

**§4c (e=3, h=1, r∉R).** VERIFIED in full. Every step was checked:
- (*) via x_* ∈ M' ∩ xU with [x_*,t²]=z, and l≠z;
- Y≤R via the direction test;
- b fixed with [b,N]≤R, and 𝒜=S⟨x,b⟩;
- E(G_v)=S⟨b⟩ on every line;
- C_* intrinsic;
- the centraliser count 2[D_b : C_{D_b}(x)] = |C_*| ≤ 4;
- C_*≠Z, hence C_*∩Z=1;
- [c,N]≤R; δ≠0; β∈{0,δ}; α=1 on ker δ;
- z, [b,t] ∈ C_*, so [b,M]=C_* has rank 2;
- the two terminal cases.

**§4d (distinct colours: excludes e=h=4, and e=4, h=3, z∈Z).** VERIFIED.
- Elision: the step "same nonzero restriction … as in §4" does not follow from §4 itself.
- The non-vanishing actually comes from Z(N₂)=S: a_i ∈ Z(D)−S would give [a_i,t²]=z, contradicting an exterior point of value ≠ z.
- Z(N₂)=S is legitimate: (N₂,S) has weight |N||W|=m in Case I, which is the CD fact. Please state this explicitly.

**§4e (repeated colours, e=h=4).** VERIFIED.
- Three-component case: OK.
- Two components with blocks 3,1: OK. The claim "N's triple block has colour z" holds because u=f(x) lies in the triple block; this should be said explicitly.
- Blocks 2,2 and 2,1,1: the fixed-space deficit argument is OK.
- Final L₀ / squares / involution-rank argument: OK. The step a₁² ≠ 1 holds because any involution of Z(D) lies in Ω₁Z(D)=S. This one-line reason should be added.

**§4f (Case I.in at e=4).** VERIFIED, with four elisions that should be written out:
1. The single-colour case (h=3, all N-values equal to z) is not mentioned. It is excluded by the colour count: one colour on the matching line against two elsewhere.
2. "Both layers elementary abelian" at e=4 is cited from §3, but §3 treats e=3. It still holds, because 𝒜 ≤ D is generated by the commuting involutions w, x, a, d together with U.
3. "x and p independent modulo S by their D-characters": correct, since [xp,D]=1 would force χ=0.
4. In the θ=1 sub-case, η=0 is used implicitly. It holds because Y has rank 2 and c∉Z.

**§4g (transfer of e=3 to Case II via involutory points).** VERIFIED.
- Every involutory point lies in H by CD maximality, and w∉H.
- The fibre count transfers because the centres are elementary abelian in II.
- z∉Z holds in II as well.
- The §§4a–c inputs are case-independent, since §3 is stated "in either case".
- The identical-character case is closed correctly.
- Consequently e=3 is closed in both Cases I and II.

**§5 (IIa with q₀=8).** VERIFIED.
- Setup: [C,N] ≤ C₀=T; s_* ∈ N₂=DC; D/F is abelian of order 8 with central plane ⟨wF, s₀F⟩, and in the C4×C2 type wF is the square.
- Operator identities: D_*T ≤ U via C_T(D)=U.
- Marker (2): [B_X,H_X,L_X] = [δ_v,L_X].
- *Elementary type.*
  - D_*S_*K has dimension 1, L_*D_*C=⟨z⟩, and B_X is the radical.
  - α is linear of rank 1. On the kernel direction δ∈U, and uniformity forces a₀=z, so ⟨z⟩ descends.
  - Closed.
- *C4×C2 type.*
  - t²J = s_*J, and D_*S_*K ≤ ⟨z⟩ with a kernel direction, so D_*S_*K=0.
  - Transport gives D_*L_*C=0, so L_*C ≤ U and L_*²C ≤ ⟨z⟩. This contradicts S_*C=Y having rank 2.
  - Closed.

**§5a (constraints for IIa.larger).** Claims no closure. Read for plausibility only and not relied on; it carries constraint information for the residual IIa.larger.

**§6 (screens).** Consistent with §A above.

**§7 (residuals).** Consistent with the audit; see §D.

---

## C. Citation check

Facts cited, all proved in CONTEXT.md / accepted earlier rounds:
- c4/test2 Cor 4 and Lemma 1;
- r3 Prop E;
- the L2/L5 reductions and their reviews;
- L5 Lemma E;
- r2 descent;
- Lemma A, F4 and F7;
- the CD fact Z(N₂)=S at weight m.

**No do-not-cite item is used.** In particular there is no use of H8.4, CJ1, C8, H4.3, H1.4, the r12 lemmas, or r13's unverified items.

---

## D. Cell disposition

| sub-branch | status | where |
|---|---|---|
| O7.I.low.A (L6 residual) | **closed** | §2, all of e=2 |
| O7.I.low.C (L6 residual) | **closed** | §2 |
| O7.I, e=3 (I.in and I.out at e=3) | **closed** | §§3, 4, 4a, 4b (with the repair above), 4c |
| O7.II, e=3 | **closed** | §4g |
| O7.I.in, e=4 | **closed** | §§4d, 4f |
| O7.I.out, e=h=4 | **closed** | §§4d, 4e |
| O7.IIa, q₀=8 | **closed** | §5 |
| O7.I.in.large: z∈Z, e≥5, h≥3, more than one point value in N | **open** | — |
| O7.I.out.large: z∉Z, e≥4 (at e=4: h≤3) | **open** | — |
| O7.IIa.larger: p=1, j=2, K and C elementary, b₀≥8, 16≤q₀≤2b₀, n=1 or n≥4, plus the §5a constraints | **open** | §5a gives constraints only |
| O7.IIb-3: p≥2, b₀≥4, 8≤q₀≤2b₀ (q₀=4 already closed by Thm C) | **open** | — |

## E. Required corrections before the next round

1. §4b, i=0 bullet: insert the p_* ∈ uR repair from §B (or another proof that p_* ∈ R).
2. §4d: replace "as in §4" by the Z(N₂)=S argument.
3. §4e: state that u=f(x) lies in the triple block, and that the involutions of Z(D) lie in S.
4. §4f: write out elisions 1–4.
5. `leaf_O7_CD.g`: document the required cwd, or use an absolute path in its `Read`.

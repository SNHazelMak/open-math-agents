# Adversarial review — `leaf_O4_equalEven` (L7)

**Verdict: minor, for a partial result only.** Both mixed-action exclusions are correct. Theorem A needs the opposite central factor on the target side and an isomorphism of output spans. The 64 surviving objects are marked pairs, not 64 distinct tensors. Neither issue changes the exclusions. **Additional verifier result:** a second, intrinsic line statistic eliminates all 64 pairs. Thus **all EE2t with $b_0=8$ and $t$ moving $\Lambda$ are excluded**. The whole Lean leaf remains open.

## 1. Mechanical screen

There is no L7 GAP script for this leaf. I ran the Python certificates from `lean\L7` and checked small controls in GAP. The numerical tests concern local tensors or groups, not witnesses.

| Action $(e_L,e_B)$ | `run_b8.py` classes | Distinct marked pairs | Passing the L6 line test |
|---|---:|---:|---:|
| (1,0) | 0 | 0 | 0 |
| (0,1) | 0 | 0 | 0 |
| (1,1) | 332 | 291826 | 64 |
| (0,0) | 124 | 1017981 | 85869 |

* I re-ran `lean\L6\leaf_O4_equalEven_check.g` from the problem directory: `[7249,276,3168]` (profiles, square actions, fixed vectors), `[9944,1652]` (CD pairs, positive residual displacement), `[1008,336]` (pencils, moving output controls), with no errors.
* In GAP, enumerating all $4^9$ binary-plane-valued matrices with the standard output transvection found no $(1,0)$ solution with the required first two row ranks. For $(0,1)$, 128 passed those ranks and equivariance, none also had rank at least two on column $y$. I also checked the wrong-side commutator simplification in $D_8$: with $r$ of order four, reflection $s$, $H=\langle s,r^2\rangle$, $b=s$, $c=1$, $a_+=sr$, one has $[bc,a_+]=[b,a_+]\ne[c,a_+]$. This is a control of the identity, not a witness.
* For $(1,1)$ the 2380 raw CD-valid outputs split as 1996 without rank-one rows, 192 with row $s$ and 192 with row $s+l$ of rank one. The latter images are exactly $\langle\alpha\rangle$ **before** output recoding. The strict normalized set is equal to `set(map(T.normal,T.ee()))`, cardinality 268. There is **no** `strict=True` flag (draft line 125); use `G.cd_ok(A) and not G.rank_one_rows(A)`.
* `chk_f0.py` returns `Counter({(1, False): 384})`. Keeping the originating matrix and mark gives 384 successful incidences, 256 distinct `(A,B,tn)` triples, 32 distinct normalized `A`, and 64 distinct `(B,tn)` pairs (32 with four and 32 with eight incidences). Of the 384, 192 have each possible rank-one row; all have $\dim[B,L]=3$ and $f_0$ outside the rank-one row's kernel. The draft's example passes. Counts in the table are after `seen` deduplication; the retained `A` for a pair is not a list of all its antecedents. This deduplication is valid for the line tests, which depend only on `(B,tn)`.

## 2. Proof and source audit

The target is `Skeleton.lean` lines 7590–7591 and 13161–13163. The conditions $a=2,e=4$ in the draft are local to EE2, not hypotheses of the whole leaf. Use $b_0=[XA_-:X]=[XA_+:X]$ from L4b §2, not the unfinished expression on line 5. The L6 §4 repair uses injectivity on **both** subgroups (the map is an isomorphism); the three retained tests in §0 match the L6 review.

**Theorem A (lines 28–40).** The result up to output isomorphism already follows from the last paragraphs of L4b §2. To make the proof precise, let $\psi$ be the paired word. At index eight, $XA_-=H$ and $XA_+=J$. On the source side $C_{A_-}(E)=A_-\cap X$ and $C_E(A_-)=B$; on the target side $C_E(A_+)=C$ and $C_{A_+}(E)=A_+\cap X$. Here $X$ centralizes $E$, and the centralizers of $H,J$ in $E$ are $B,C$. Taking quotients indeed gives $b:H/X\to E/C\simeq B/U$ and $j:C/U\simeq E/B\to J/X$.

Line 37 is false for $a_+$: one has $[bc,a_-]=[c,a_-]$ but **$[bc,a_+]=[b,a_+]$**, since $C=Z(J)$. The two output groups need not even be the same subgroup. The corrected equation is

$$
\psi|_{[C,H]}(\beta(h,c))=\theta(j(c),b(h)).
$$

Indeed $\psi$ carries $[E,A_-]=[C,H]$ isomorphically onto $[A_+,E]=[B,J]$; the reversal of commutators does not matter in an elementary abelian output. This is exactly the equivalence used by the code. No cover is required for this step. L6 also used the cover to impose all row ranks, not merely to force $b_0=8$.

**Corollary A′.** L4b §§1, 3b, 6 and L6 §§2–3 give the generic facts listed: $J,C$ are intrinsic in each line, the moving $w$ leaves elementary centre $R$, and both input quotients are elementary. $C_C(F)=UW$ gives the marked kernel $\langle w+U\rangle$ and rank two. A kernel isomorphism transports $(M/H,B/U)$ to $(N/J,C/W)$, so the pencil is indeed the restriction to $\Lambda$. Strict fixed index outside $J$ applies to all seven nonzero rows of each line. These facts do not require a cover.

CD1–CD3 follow as stated, using the repaired transpose for CD2. For CD4 a row plane lifts to a subgroup of order $4|X|$ centralizing a subgroup of $E$ of order at least $|E|/2$, overweight. **CD1 and CD3 alone do not prove line 58:** the matrix `((0,1,2),(1,2,0),(0,0,2))` satisfies both but has two rank-one rows. Instead, a non-cover gives an intermediate plane $Y/X$ by L4b §1. Optimality makes its fixed subgroup in $C/U$ a line. The corresponding nonzero input to $\beta$ has rank one by faithfulness, so it supplies a rank-one row $j_0$ of $\theta$. Two such rows would have a nonzero common kernel vector, giving a column of rank at most one, contrary to **CD2**. CD1 puts $j_0$ outside $\Lambda$. The rank-one row gives the asserted $J$-side line member by equality of weights; its kernel is **$b(Y/X)$** in $B/U$, not $Y/U$.

**Actions and hand exclusions.** The two input actions square to one, $s$ is fixed, and $(t-1)U=\langle\alpha\rangle$. For a fixed column represented by $b$, $(t-1)b\in U$, hence $(t^2-1)b=(1+t)(t-1)b\in\langle\alpha\rangle$. At $(1,0)$, equivariance gives $\theta(l,b)=\alpha c(\theta(m,b))$ for every column, contradicting CD1. At $(0,1)$ every row is fixed, so $\theta(j,y)=\alpha c(\theta(j,v))$ for every row, contradicting CD2. The latter needs no norm argument. Line 107 should list only $(0,1)$ under fixed $\Lambda$; $(1,0)$ belongs under moving $\Lambda$.

**Exhaustiveness.** `constraints` expands equivariance including the cross term at $(m,v)$. `forced` solves only equations with a known right side and a single unknown term. In `enum`, bits 0,1 represent $\alpha,u$; at the first new independent fixed component one may name the new basis vector $2^n$, adding $u$ if its coordinate is one. This accounts for all output dimensions. `cd_ok` checks all three pencil rows, all nonzero inputs and all seven planes. In type $(0,0)$ the nonzero $s$ row has image $\langle\alpha\rangle$ by the norm identity, so the basis normalization to `(0,0,1)` and the subsequent stabilizer reduction are legitimate. After testing the action, `normal` just changes output coordinates. The L6 `marked` and `embeddings` loops use only the rank-two mark, its kernel, and the independent pencil comparison: all ordered pencil bases, all completions of the kernel column and all injective output extensions up to first independence are tested. The arbitrary completions on the transpose side only change coordinates and permute lines or add the common row. No rank-two hypothesis on *all* $\theta$ rows enters these loops. `regular` tests all nonzero row and column combinations.

**Citations.** The source chain is the accepted L4b §§1–2, 3b, 6–9 with the L4d corrections, the L5 row in CASETREE and L6 §§1–6 with its review. In particular the CD inputs are from c4 H2.1–H2.3 as repaired for sections in L4d; descent here is only the preserved-subgroup argument behind F13. The specific tensor statements are proved in those local sources, not asserted independently by `CONTEXT.md`. No prohibited citation is needed; in particular this is not the unverified r13 order-8192 O4 argument. The speculative lattice and descent paragraphs do not constitute proofs and are not used. No quotient by $\langle\alpha\rangle$ is justified merely by the row image.

## 3. Verifier addition: W8n is impossible

Use the first coordinate of the L4b §5e incidence invariant. For the intrinsic line commutator tensor $T_v:(G_v/J)\times(C/R)\to [C,G_v]$, form the sorted list, with multiplicities,

$$
\left(\#\{0\ne gJ:y\in\operatorname{im}T_v(gJ,-)\}\right)_{0\ne y\in[C,G_v]} .
$$

An isomorphism induces bijections of all three spaces preserving evaluation. In particular the output space is the **span** of all entries, and the list cannot change. This statistic does not choose a basis, identify a preferred direction, or require a line isomorphism preserving $N$.

Run the following from `lean\L7` with Python 3. The two mixed actions were already eliminated by hand. For $(1,1)$ I include the cover as a check.

```python
from collections import Counter
import run_b8 as R
G, T = R.G, R.T

def signature(L):
    images = [set(T.span(r)) for r in T.rowsum(L)[1:]]
    outputs = set(T.span(sum(L, ()))) - {0}
    return tuple(sorted(sum(y in row for row in images) for y in outputs))

As = {T.normal(G.matrix(a)) for a in G.enum(1, 1) if G.cd_ok(G.matrix(a))}
seen, hist = set(), Counter()
for A in sorted(As):
    for B in T.marked(A):
        for tn in set(T.embeddings(A[:2], B)):
            if (B, tn) in seen:
                continue
            seen.add((B, tn))
            if not T.regular(B, tn):
                continue
            f, g, h = B
            lines = [(tn, (0,) + f, (0,) + v) for v in (g, h, T.plus(g, h))]
            hist[tuple(sorted(map(signature, lines)))] += 1
print(len(As), len(seen), hist)
assert not any(p == q == r for p, q, r in hist)
```

With 332 matrices and 291826 pairs the entire histogram is:

| Multiplicity | Three sorted signatures (digits are counts) |
|---:|---|
| 32 | `2334566`, `3444455`, `3444455` |
| 32 | `4555666`, `4555666`, `5555557` |

Both triples have two different signatures. Thus **no W8n tensor can come from three isomorphic lines**. For a control, the fixed-action pair `B=((0,1,2),(4,8,0),(8,12,0))`, `tn=(16,0,18,3)` from `A=((1,2,0),(2,3,4),(0,0,8))` passes both tests. It is not a witness.

## 4. Residual split

Keep the earlier predicates, including L4b §9 and the L6 review §5 restrictions and displacement/growth tests. The new exclusions at $b_0=8$ are $(1,0)$ and $(0,1)$ by the repaired draft, plus $(1,1)$ by §3 above. What remains:

* EE1r, EE2l, EE3s, EE3l unchanged.
* EE2s-fix and EE2s-move unchanged ($b_0=4$).
* EE2t-fix$\Lambda$ and EE2t-move$\Lambda$ at $b_0=4$ unchanged.
* EE2t-fix$\Lambda$ at $b_0=8$ with $t$ fixing $B/U$ (W8f), subject also to equality of the new signatures. The 85869 count is **before** this extra filter.

No change to `Skeleton.lean` is warranted.

# L9 closer — `leaf_O4_equalEven` (draft)

**Status: whole leaf NOT closed.** I found no uniform argument that closes all nine L7 residual cells. This round only shrinks the W8f cell (the one computational cell). It does not close it. The other eight cells are unchanged. See the table in §5.

Sources:
- L4b draft §§1–9: setup, paired exit, cuts.
- L6 draft and review: displacement test, EE2s/EE2t at $b_0=4$, tensor code.
- L7 draft and review: Theorem A, the $b_0=8$ action types, the intrinsic signature (review §3).
- `CASETREE.md` "L7 residual cells per attack".

Notation is as in L4b §1: $H,J$ are the CD tops; $B=Z(H)$, $C=Z(J)$, $X=H\cap J$, $E=BC$, $I=B\cap C$, $F=H\cap D$, $L=J\cap D$, $q=[H:X]=4a$, $[L:X]=2a$.

## 1. Repairs carried over from the L7 review (binding for any reuse of L7 Theorem A)

1. **The bilinear identity in Theorem A.** The correct statement is $\psi|_{[C,H]}(\beta(h,c))=\theta(j(c),b(h))$, because $[bc,a_+]=[b,a_+]$. The source side needs the central factor opposite to the target side. The result holds up to an isomorphism of the output **spans**.
2. **The unique rank-one row $j_0$.** Its existence uses the CD2 argument (L7 review), not CD1+CD3. Its kernel is $b(Y/X)$.
3. **No strict flag.** The code has no `strict=True` flag. Strict fixed index on all seven nonzero rows of each line is imposed by `T.regular`/`T.test` (rank ≥ 2 for every nonzero row combination).
4. **Marked pairs vs tensors.** The L7 counts (e.g. 85,869) are numbers of marked pairs $(B,t_n)$. They are not numbers of non-isomorphic tensors.

## 2. Uniform attempts (record of what does NOT work)

The aim was one argument that covers EE1r, EE2l, EE3s, EE3l and the $b_0=4$ cells together. The following were tried. None gives a contradiction.

* **CD-lattice index counting.** Equal weight together with $[H:X]=[J:X]=[B:I]=[C:I]=q$ and $[D:FL]=e/(2a)$ gives only identities that are already used in L4b §1. These are the weight balances of $X$, $E$, $FL$ and $D$. Every residual cell satisfies them by construction: they are the hypotheses that define the cells.
* **"Members of $M$ inside $D$ are members of $D$". FALSE in general.** A CD member $K\le D$ of $M$ has CD partner $C_M(K)$, which need not lie in $D$. Then $|K|\,|C_D(K)|<|K|\,|C_M(K)|$, so $K$ need not be a member of $\mathcal{CD}(D)$. So one cannot identify $[E,X]$, or $L(D)$, with "all members of $M$ inside $D$". Any uniform proof through such an identification is invalid. This kills the most natural uniform route: compare the CD lattice of $D$ with the sublattice of $\mathcal{CD}(M)$ below $D$.
* **Lemma X (T5) for $L/X$ acting on $B$.** It gives fixed-point bounds $|C_B(\ell)|\ge |B|/q$ for $\ell\in L-X$. In EE2l/EE3l these are compatible with $L/X$ noncyclic of order $2a\ge 8$. There is no contradiction without the extra structure that the $b_0=4$ / $b_0=8$ tensor analysis supplies, and that structure is only available at small $a$.
* **Weight bound for $JD$ in $N$.** $m_N(JD)\le m_N(J)$ together with imageN $=2$ reproduces $[D:FL]=e/(2a)$. Nothing new.

Conclusion: the four "unbounded" cells EE1r, EE2l, EE3s and EE3l have no common lever. Each needs its own new input (power structure of $A$; noncyclic $L/X$ with $a\ge4$; elementary $H/X,J/X$ at $a=2$).

## 3. New result: the W8f cell (EE2t-fix$\Lambda$, $b_0=8$, action type (0,0))

**Setting.** This is L7 Corollary A′ and the L6 line test: every potential witness yields a marked pair $(B,t_n)$ over a CD-admissible $\theta$-class $A$. The three lines through $N$ are $\ell_v=(t_n,(0)+f,(0)+v)$ for $v\in\{g,h,g\oplus h\}$. Each line is a tensor $(G_v/J)\times(C/R)\to[C,G_v]$. The element $t$ fixes $\Lambda$ and $B/U$, so it permutes the three lines transitively. Hence **the three line tensors are pairwise isomorphic**, and any isomorphism invariant must agree on them.

**Invariant 1** (L7 review §3, intrinsic signature). Take every nonzero $y$ in the output span. Count the nonzero row combinations whose image contains $y$. The sorted list of these counts is the invariant. It is basis-free (review §3, line 53), so it is invariant under the GL reduction used for type (0,0).

**Invariant 2** (new this round, same proof of invariance). This is Invariant 1 applied to the transposed tensor, i.e. column combinations. The roles of the two input spaces are symmetric under tensor isomorphism, and the output span is the same. Added to it are the sorted rank multisets of all nonzero row combinations and of all nonzero column combinations.

**Computation.** Run from `lean/L9`:
```
py leaf_O4_equalEven_w8f.py 1 1          # validation (W8n): reproduces L7 review
py leaf_O4_equalEven_w8f.py 0 0          # W8f, Invariant 1
py leaf_O4_equalEven_w8f.py 0 0 strong   # W8f, Invariants 1+2
```
The script reuses `L7/run_b8.py` unchanged for the enumeration, the CD filter, the canonical form `canon00`, `T.marked`, `T.embeddings` and `T.regular`.

* Validation on (1,1): 332 classes, 291,826 marked pairs, 64 line-test survivors and **0** signature-equal survivors. The two signature triples are identical to the review's.
* W8f (0,0), Invariant 1: 124 $\theta$-classes, 1,017,981 marked pairs, 85,869 line-test survivors and **1,935 signature-equal survivors** (476 s). There are 1,030 distinct signature triples. Output: `w8f_00.out`.

  The survivors include the review's control pair `A=((1,2,0),(2,3,4),(0,0,8))`, `B=((0,1,2),(4,8,0),(8,12,0))`, `tn=(16,0,18,3)`. They all have the common signature `(0,0,0,1×11,2×10,3,3,4×5)`, a 31-element list. So the output span has rank 5.
* W8f (0,0), Invariants 1+2: see §3a (filled in from `w8f_00_strong.out`).

**Status of W8f:** reduced from 85,869 to 1,935 marked pairs (Invariant 1), and not further by Invariant 2 (§3a). W8f is **not closed**. Signature equality is necessary for line isomorphism but not sufficient. To close W8f, the next step is an exact tensor-isomorphism test on the survivors: GL(3)×GL(4) acting on the inputs, plus a linear bijection of the output spans.

### 3a. Strong-invariant run

`w8f_00_strong.out` (642 s): **still 1,935 survivors**, with 1,065 distinct invariant triples. Invariant 2 removes nothing beyond Invariant 1. For example, the control pair has column signature `(0,0,0,1×9,2×6,3×4,4×6,8,8,8)`, row ranks `(2,2,3,3,3,4,4)` and column ranks `(1,1,2,2,2,3×10)`, and all three are the same on all three lines. The survivors are therefore plausibly genuine isomorphic triples. W8f then needs a structural (non-line) argument or the exact isomorphism test, followed by a group-level obstruction.

## 4. What remains (exhaustive refinement of the leaf, unchanged except W8f)

The leaf splits exhaustively as in L4b §9 and L6 §6:
- EE1 ($a=1$) splits as EE1 with $[I:U]=2$ (closed, L4b §5) ∪ EE1r.
- EE2 ($e=2a$) splits by $a$:
  - $a=2$ splits by $b_0$:
    - $b_0=4$: EE2s-fix, EE2s-move, EE2t-fix$\Lambda$, EE2t-move$\Lambda$, EE2t-cover (closed, L6).
    - $b_0=8$: types (1,0) and (0,1) (closed, L7), (1,1) (closed, L7 review), (0,0) = W8f.
  - $a\ge4$: L/X cyclic (closed, L4b §3) or EE2l.
- EE3 ($e>2a$) splits as $a=2$ (EE3s, or closed by the non-elementary cut) ∪ $a\ge4$ (EE3l, or cyclic closed).

## 5. Table: L7 residual cells → status after L9

| # | L7 residual cell | Status after L9 | Closure / remark |
|---|---|---|---|
| 1 | EE1r ($a=1$, $[I:U]\ge4$, power containment fails, $A$ noncyclic) | **OPEN** | no uniform lever (§2) |
| 2 | EE2l ($a\ge4$, $e=2a$, $L/X$ noncyclic) | **OPEN** | Lemma X bounds consistent (§2) |
| 3 | EE3s ($a=2$, $e>4$, $H/X,J/X$ elementary) | **OPEN** | — |
| 4 | EE3l ($a\ge4$, $e>2a$, $L/X$ noncyclic) | **OPEN** | — |
| 5 | EE2s-fix ($b_0=4$, $t$ trivial on $P_0$) | **OPEN** | — |
| 6 | EE2s-move ($b_0=4$, $t$ moves $P_0$) | **OPEN** | — |
| 7 | EE2t-fix$\Lambda$, $b_0=4$ | **OPEN** | — |
| 8 | EE2t-move$\Lambda$, $b_0=4$ | **OPEN** | — |
| 9 | W8f (EE2t-fix$\Lambda$, $b_0=8$, type (0,0)) | **REDUCED** | 85,869 → 1,935 marked pairs by Invariant 1 (§3); Invariant 2 removes none (§3a) |

Closed earlier and not re-listed: EE1 with $[I:U]=2$, the cyclic and non-elementary cuts, EE2t-cover, $b_0=8$ types (1,0), (0,1) and (1,1).

**Verdict:** the whole leaf is not closed in L9.


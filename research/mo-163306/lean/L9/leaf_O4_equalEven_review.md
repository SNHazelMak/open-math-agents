# L9 adversarial review — `leaf_O4_equalEven`

**Verdict: no_proof.** The draft explicitly leaves all nine L7 cells open. The W8f computation counts a filter which the L7 review §3 and `CASETREE.md` already require. No L7 residual cell, including W8f, is eliminated. The extra invariant removes no further marked pair. Keep `Skeleton.lean` unchanged.

## 1. Mechanical screen

There is no L9 GAP script for this leaf. I reran the inherited `L6/leaf_O4_equalEven_check.g` in GAP: `[7249,276,3168]` profiles/square actions/fixed vectors, `[9944,1652]` CD pairs/positive displacements, `[1008,336]` pencils/moving controls, no errors. Two additional small controls:

* In $C_4\times C_2^2$ with the first factor as $N$, an order-four generator of $N$ fixes **all three** lines by conjugation. This tests the quotient action, not the witness conditions.
* In the dihedral group $M$ of order eight with cyclic $D$ of order four and $K=Z(M)$, both CD maxima are 16. The two centralizer orders are 8 and 4, and the weights of $K$ are 16 and 8. Thus the general warning in §2 about CD members is sound, provided equal ambient maxima are assumed.

I tested `sig2` on all 256 binary $2\times2$ tensors with two-dimensional output, changing the input bases and swapping the two output coordinates. There were no failures. `py -B leaf_O4_equalEven_w8f.py 1 1` reproduced 332 matrices, 291,826 marked pairs, 64 passing the L6 test, then zero survivors. The two signature triples each occur 32 times as in L7.

I replayed the full $(0,0)$ enumeration in one pass using the L7/L6 loops, cached spans and row sums, and an independent incidence counter. For each normalized line I counted the members of each nonzero contraction image **once** (excluding zero), padding the multiset with zeros to length $2^{\dim\mathrm{span}}-1$. I reproduced 124 classes, 1,017,981 pairs, 85,869 passing the line test, 1,030 weak and 1,065 strong unordered triples, and **1,935 survivors for both tests**.

**Line 50 is false if applied to all survivors.** The output is not always rank five. The first ten printed examples are not a census. Here is the full distribution:

| Output dimension | Multiplicities of counts 0, 1, 2, 3, 4 | Pairs |
|---|---|---:|
| 5 | 3, 11, 10, 2, 5 | 16 |
| 6 | 24, 28, 6, 3, 2 | 232 |
| 6 | 26, 23, 10, 2, 2 | 116 |
| 7 | 82, 37, 6, 0, 2 | 1,571 |

For example `A=((1,2,0),(2,4,8),(0,0,7))`, `B=((0,1,2),(4,8,0),(8,14,0))`, `tn=(16,0,19,32)` passes the unmodified `cd_ok`, `marked`, `embeddings`, `regular` and `sig2` checks and gives the first rank-six profile.

**Verifier addition: all 1,935 triples pass exact tensor isomorphism.** In every case the three normalized matrices already coincide. `T.normal` codes the first independent outputs by consecutive basis elements and extends linearly to their span. Thus equal normalized matrices exhibit an output isomorphism with both input bases unchanged. To reproduce, initialize `dist = Counter()` before the draft loop and insert this inside the equal-signature branch of the strong run:

```python
assert len({T.normal(line) for line in lines}) == 1
dist[tuple(sorted(Counter(sig[0][0]).items()))] += 1
```

This explains why Invariant 2 has no effect and rules out the proposed exact test as a way to reduce W8f further. It says nothing about realization by groups.

## 2. Proof audit

* **Scope and sources.** `Skeleton.lean` lines 7590–7591 and 13161–13163 concern equal weight, $e\ge4$, image two and the additional branch and fixed-restriction hypotheses, not just $a=2,e=4$. `aletheia/CONTEXT.md` supports the Case 2 quotients, round 2 Lemma 10 descent and the c4 CD inputs. The detailed local claims are not theorems of `CONTEXT.md` itself. They are in L4b §§1–9 with the L4d review repairs, L6 §§1–6 with its review, and the **repaired** L7 Theorem A, Corollary A′ and review §§2–4. The exponent bound is L6 `xcut_review.md` §2. No prohibited result is needed, in particular not r13's unverified order-8192 O4 argument.
* **§1.** The opposite central factors and output-span isomorphism are correct: the paired word exchanges the two slots and transports $[C,H]$ onto $[B,J]$. A non-cover plane gives existence of the rank-one row by optimality and faithfulness; CD2 gives **uniqueness** since two such kernels would have a common nonzero vector. In W8f the fixed-column norm identity also gives the rank-one $s$ row. The kernel is $b(Y/X)$. The code actually calls `regular` → `profile`, not `test`; `profile` checks all seven rows and uses all 15 nonzero columns. The counts are of distinct `(B,tn)` pairs, not tensor isomorphism classes or groups.
* **§2.** The index formula is right but is not a consequence of the weight inequality in line 27. Directly $[D:L]=[JD:J]=e/2$ and $[FL:L]=[F:X]=a$, whence $[D:FL]=e/(2a)$. The weight inequality only gives $[JD:J]\le[C:C_C(D)]$ (strict if $JD>J$). Similarly $|C_B(\ell)|\ge |B|/q$ follows from $I=C_B(L)$, not Lemma X. Faithfulness follows from $L\cap C_P(B)=X$ and strict CD gives the requisite fixed indices. Lemma X gives $\exp(L/X)^2\le2[B:I]=8a$. The failed attempts do not prove that a common argument cannot exist.
* **§3, line 33: false transitivity claim.** Every $G_v$ is normal in $P$ since $P/N$ is abelian. In particular $t\in N$ fixes each line; a 2-element cannot even induce a three-cycle. The needed conclusion follows instead from the **witness hypothesis** $G_v\simeq G_{v'}$. By L4b §1 and L6 §§2–3, $J,C$ are the CD top and bottom in each line and $R=\Omega_1 Z(G_v)$. An arbitrary isomorphism therefore induces linear bijections on $G_v/J,C/R,[C,G_v]$ preserving evaluation. It need not preserve $N$. This repairs the premise for both signatures.
* **Invariants and enumeration.** The output bijection permutes all nonzero outputs, including those attained by no individual row. The input bijections permute all nonzero contractions in each slot and preserve their image dimensions. Thus both sorted incidence lists and both rank multisets are intrinsic. No interchange of the unequal-dimensional input spaces is assumed. The L7 norm cut, stabilizer reduction, transpose mark, independent pencil embeddings and L6 line tests are unchanged. Deduplicating `(B,tn)` is valid here because those data determine the three lines; it would lose antecedents for tests involving the original $A$.

**Exact control.** For the draft's displayed pair, all three tensors are actually isomorphic even with identity input maps. The first two rows use only the span of the bit vectors $1,2,16$. Fix that span pointwise. On the complementary plane send the ordered basis $(4,8)$ to $(8,12)$ or $(12,4)$, respectively. These invertible output maps take the third row $(0,4,8,0)$ to the other two. I also checked that `T.normal` returns the same matrix on all three lines. Both signatures and the rank lists in §3a agree for this example. Consequently even an exact tensor-isomorphism test **alone** cannot eliminate all marked pairs. This is not a group witness.

## 3. Residual split

Correct §4 before reuse: EE1 already excludes $[I:U]\le2$ (not just equality to two), the power-cut cases and cyclic $A$. For the EE2/EE3 split require $a>1$, and retain the paired exit, noncyclic quotient, L4b §9 restrictions and L6 review §5 tests throughout. **EE2t-cover belongs at $b_0=8$, not 4**: a cover forces $XA_-=H$, hence $b_0=[H:X]=8$. The earlier L6 exclusion stands; the two mixed actions and the moving/moving action were already eliminated in L7.

The §5 list agrees with the nine L7 residuals: EE1r, EE2l, EE3s, EE3l, EE2s-fix, EE2s-move, EE2t-fixΛ and EE2t-moveΛ at $b_0=4$, and W8f at $b_0=8$. **No new closed or split subbranch.**

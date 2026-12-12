# Index-four additive supports for AME(8,4), for every abelian choice of site groups

**Verdict: the claim holds for duals of size 64.** With even one cyclic site there is no additive support of size 1,024 and strength four. With eight Klein-four sites there **are** such supports, but none carries an AME state. These are different obstructions. The mixed result was checked by an exhaustive enumeration independent of the team's three-site frame argument and of the binary archive.

## The theorem and the reduction to codes

Choose any local orthonormal basis at each of eight four-dimensional sites and label it bijectively by an abelian group $G_i$ of order four. Put $G=\prod_iG_i$. Let $D\le G$ have order $4\cdot4^4=1024$, and let $a\in G$.

**Theorem (computer-assisted).** No normalized pure state supported **inside** $a+D$ has all its four-site marginals equal to $I_{256}/256$. This includes arbitrary complex amplitudes and strict subsets of the coset. “Index four” means four rows per four-symbol tuple on each four-site projection of a strength-four array; it is **not** the subgroup index $[G:D]$, which is 64.

Indeed, for each four-set $T$ every diagonal entry of the marginal is $1/256$, so the support must project onto $G_T$. Translation is a product of local permutations. Thus $\pi_T(D)=G_T$ is necessary; when it holds, the homomorphism has fibres of size four. Define the character annihilator

$$
B=D^\perp=\{\chi\in\widehat G:\chi|_D=1\}, \qquad |B|=|G/D|=64.
$$

A proper image $\pi_T(D)<G_T$ admits a nontrivial character of its quotient, yielding a nontrivial element of $B$ supported on $T$; the converse is immediate by restriction. Hence surjectivity on every four-set is equivalent to minimum **site** weight $d(B)\ge5$. Conversely any such $B$ gives $D=B^\perp$ of the requisite size and strength, not necessarily a state. Each dual site group has the same type as its primal group. A four-site projection of **$B$ is injective**, since a nonzero kernel word would have support in the complementary four sites.

## 1. Order-four words: three counting contradictions

Write $z=\#\{i:G_i\simeq\mathbb Z_4\}$ and $B\simeq\mathbb Z_4^r\times\mathbb F_2^{6-2r}$, $0\le r\le3$. Then $|2B|=2^r$ and $|B[2]|=2^{6-r}$, where $B[2]=\{b:2b=0\}$. For $r>0$, $2B$ is binary and supported only on the cyclic sites, with local values $0,2$. A nontrivial projection there detects exactly half of $2B$; a trivial one detects none. Counting nonzero site incidences gives $5(2^r-1)\le z\,2^{r-1}$.

| $r$ | Consequence for $z$ | Contradiction |
|---|---|---|
| 1 | $z\ge5$ | On four cyclic sites the 32 elements of $B[2]$ must inject into $2^4=16$ tuples. |
| 2 | $2z\ge15$, hence $z=8$ | $B[2]$ has 16 words. Its 15 nonzero words need $\ge75$ incidences; eight binary projections contribute at most $8\cdot8=64$. |
| 3 | $4z\ge35$, hence $z\ge9$ | Only eight sites exist. |

As a check, `direct.py` constructs all 64 abstract words and all 64 homomorphisms to a cyclic site for each type. The respective maximum numbers detected on $2B$ and $B[2]$ are $(1,16),(2,8),(4,4)$ for $r=1,2,3$.

These are contradictions for **order 64 and distance at least five**, not for unspecified $M$ in $(8,M,5)$. For example, $(1,1,1,1,1,0,0,0)$ generates an order-four code of distance exactly five in $\mathbb Z_4^8$.

## 2. Elementary case: why exactly one rank-one site would be needed

Now $B\simeq\mathbb F_2^6$. Let $s_i=\log_2|\pi_i(B)|$. A Klein site has $s_i\le2$; a cyclic site has $s_i\le1$ because its image lies in $\{0,2\}$.

Suppose two distinct sites satisfy $s_i+s_j\le2$. Shorten: take the joint **zero** fibre and delete those two coordinates. Its size is $m=64/|\pi_{ij}(B)|\ge64/2^{s_i+s_j}\ge16$, with no independence assumption on the projections. Deleting the forced zeros keeps the words distinct and the distance at least five. Each remaining coordinate has image of order $q\le4$; its zero fibre has size $m/q$. The six coordinates therefore contribute at most $6(3/4)m$ to total weight, versus at least $5(m-1)$. The lower minus the upper bound is $m/2-5>0$.

This rules out **two** rank-at-most-one sites and also **one rank-zero** site paired with any other site, even of rank two. For $z\ge1$ only $z=1$ with profile $(1,2,2,2,2,2,2,2)$ remains. This is a necessary profile, not an existence assertion.

On the marked site the dual symbol is $2p$, $p\in\mathbb F_2$. Replacing it by $(p,0)$ embeds the putative dual as a six-dimensional binary code in $(\mathbb F_2^2)^8$, preserving all word weights and giving a rank-one site. Conversely a rank-one binary site can be put in this form by a local invertible linear map. On the *primal* site, relabel $t\in\{0,1,2,3\}$ by $(t\bmod2,\lfloor t/2\rfloor)$: the character $i^{(2p)t}=(-1)^{p(t\bmod2)}$ is exactly the binary dot-pairing character after relabelling. This is a symbol bijection, not an isomorphism of the two order-four groups.

## 3. Direct independent enumeration: no completion

`direct.py` uses only integer arithmetic and reads no archive or team code. Fix the marked site and **any** three of the other sites. Their effective symbols occupy $1+2+2+2=7$ bits. By four-site injectivity the projected messages are exactly a six-dimensional hyperplane $U$ of $\mathbb F_2^7$. The program takes all 127 nonzero normals, not just symmetry representatives. Ten hyperplanes fail the prescribed site ranks: their normal is supported on just one block ($1+3\cdot3=10$ choices).

For each remaining $U$, enumerate its 63 nonzero physical messages. Any possible new rank-two Klein site has two distinct nonzero binary functionals on $U$ as output bits. Every functional extends to $\mathbb F_2^7$, so evaluating all 128 ambient functionals and removing duplicates and zero gives all 63. The common zero sets of pairs give $\binom{63}{2}/3=651$ different kernels (the annihilating two-plane has three unordered bases). Each contains 15 nonzero messages. A kernel determines exactly which messages vanish there; this suffices for distance in an additive code. Kernels may repeat at distinct sites.

**Counting method.** For each nonzero message, count its zeros on the first four sites. It may have at most three zeros after all eight sites are assigned. List every legal pair of additional kernels, including equal kernels. Join pairs $(i,j)$ and $(k,l)$ in the order $i\le j\le k\le l$. After the left pair, the right pair's **union** must miss every message already at three zeros, and its **intersection** must miss every message already at two or more zeros. These tests are necessary and sufficient, message by message. Sorting loses only permutations of the four remaining Klein sites; overlapping or repeated sites are not discarded. No phase, frame-existence test, deadline or solver verdict enters the count.

Here $b$ is the normal's marked bit and $k$ the number of its nonzero two-bit blocks. Counts are **per hyperplane**, grouping equal outputs *after* enumeration. They count kernel multisets, not inequivalent codes.

| $(b,k)$ | Hyperplanes | 5-site prefixes | 6-site | 7-site | Complete, 8-site |
|---|---:|---:|---:|---:|---:|
| $(0,2)$ | 27 | 108 | 720 | 240 | 0 |
| $(0,3)$ | 27 | 214 | 4,344 | 5,688 | 0 |
| $(1,1)$ | 9 | 72 | 252 | 192 | 0 |
| $(1,2)$ | 27 | 144 | 2,160 | 1,536 | 0 |
| $(1,3)$ | 27 | 284 | 7,232 | 10,760 | 0 |

Thus not one of the 117 admissible projected message spaces extends. As a **positive control**, the same join, with first four all-Klein symbols $(x,y,z,x+y+z)$ over $\mathbb F_4$ and 21 projective linear forms available for the other sites, gives $(21,152,462,610)$. A separate scalar loop over multisets and actual symbols of all 63 nonzero messages gives exactly these counts. Only the positive control restricts to $\mathbb F_4$-linear forms.

**Check against the team's frame counts.** A frame here means three rank-two sites whose six generator columns are independent. If a triple is not a frame, some nonzero word vanishes there. It has weight exactly five and cannot witness a different triple. With no frame there would be at least 56 weight-five words, giving total weight at most $56\cdot5+7\cdot8=336$. The remaining profile actually has total weight $32+7\cdot48=368$, so a frame exists. This also avoids relying on the team's MacWilliams subroutine. Independently, `direct.py` checked its general binary test: of the 120 distributions with $A_0=1$, $A_1=\cdots=A_4=0$, $A_5\ge56$ and $\sum A_i=64$, the first negative or nonintegral dual coefficient occurs at degree 1, 2, or 3 for 114, 5, or 1 distributions respectively. The coefficients are those of $64^{-1}\sum_w A_w(1+3t)^{8-w}(1-t)^w$.

With a frame fixed, the marked functional has one, two or three nonzero frame components. These are exactly the three line orbits: the frame group permutes its three blocks and acts transitively on the three nonzero vectors in each. Our $b=1$ rows reproduce all four prefix counts in the team's `census.json` for lines 1, 5, 21. The $b=0$ rows also test initial triples which are **not** frames. The original smoke-test assertion in `progress.log` expected a positive candidate and failed; neither that exception nor the later `summary.json` zero is evidence of exhaustiveness by itself. With zero supports there are no mixed phase certificates to check.

## 4. Archive check and the all-Klein theorem

`archive.py` independently rebuilt the 715 binary site subspaces (1 zero, 63 one-dimensional, 651 two-dimensional) and the frame orbit ordering, using elementary within-block swaps/shears and swaps of adjacent blocks. It unpacked the five base-715 digits of each class key at fixed width and matched the resulting configuration, including the three fixed sites, to `classes.jsonl`. It queried **only class keys**, not verdicts, in the read-only SQLite archive. It also evaluated the actual symbols of all 64 messages for each physical configuration.

* The JSON and SQLite sets have the same **1,579 distinct class keys**. All 1,579 physical codes have minimum site weight five and rank two at **every** site.
* For all 1,579 class keys and all 51,335 distinct recorded rooted keys, the minimum residual subspace **size** is four (dimension two). A rank-one site could not be hidden in the fixed frame: three site spaces of dimensions $1,2,2$ span at most five dimensions. Thus it would necessarily appear in the five residual digits.

Archive absence requires **completeness**, not just 1,579 negative labels. The accepted [binary draft](../fde80ef3-27c7-4640-bbe5-bfc9c2ade798/draft_1.md) and [referee report](../fde80ef3-27c7-4640-bbe5-bfc9c2ade798/review_1.md) supply that result up to $\mathrm{GL}(2,2)^8\rtimes S_8$, which preserves the multiset of site ranks. This gives a second exclusion of the mixed profile; §3 does not depend on completeness of the archive.

For $z=0$, the same **refereed, repaired theorem** gives the distinct quantum step: for any candidate supported inside one of the binary $D$, the diagonal conditions force all 1,024 probabilities to be $1/1024$; no unrestricted complex phases solve the cut equations on any class. Use the repaired argument for key `85848042902006`, not the original archive's false conflict from packing faces of different physical blocks together. This audit applies that theorem; it does not claim to have rerun its phase computations. Together with §§1–3 and translation, this proves the stated theorem for every product of abelian order-four site groups.

## Reproduction, provenance and limits

From `research\ame84`, run sequentially. Both scripts are Python standard library only and write nothing themselves; the saved outputs here are `direct.out` and `archive.out`.

```powershell
$p = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$o = 'notes\aletheia\ed2a015d-fec5-448b-83c5-8207eeb2955e'
foreach ($s in 'direct','archive') {
    & $p -B "$o\$s.py"
    if ($LASTEXITCODE) { throw "$s failed" }
}
```

Binary input SHA-256: `94ee27fe-…\exact\classes.jsonl` = `34baa3ef02189246af8d270c8898d37ebf9646fe92a3c7218a673ad93c6566d2`; `ca83a689-…\exact\classes.sqlite` = `44d728a87da90665ad0cce7c6154363fef1af2807f0db41b9578a2fb6bd43847`. The mixed comparison is to `teams\55142a4b-9018-4cb8-bfb2-a2ffcfea2bf0\exact\{mixed.py,notebook.md,census.json,progress.log,summary.json}`. The board brief and findings were leads, not premises. The earlier [index-1/2 draft, proof of B3](../nogo-index12/draft_2.md) already encountered this order-64 mixed dual and checked the rank-one obstruction by shortening/extension; it is not necessary to assume its covering-radius computation here.

**Gap and scope.** No outstanding case was found within the stated theorem. It is computer-assisted, not formally verified. The all-Klein phase exclusion inherits the referee's trust boundary, including the modular-lattice implementation and solver calls without individual proof traces. Order-1,024 subgroups of an all-cyclic alphabet do exist: for example, $\mathbb Z_4^5\times\{0\}^3$ lacks strength four. Cardinality 1,024 alone imposes no additive structure. Nonadditive arrays not contained in the specified cosets, supports of other sizes not so contained, and unrestricted AME(8,4) existence are not decided. No SDP, timeout or restricted negative SAT instance is used for the mixed exclusion.

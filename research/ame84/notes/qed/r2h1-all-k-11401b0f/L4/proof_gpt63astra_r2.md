# L4, round 2 — multiplicity 254 is impossible

**Status: partial.** I exclude $k=254$ (**computer-assisted exact**) without putting any character on the holes. The proof includes a new **proved** distance bound from balance alone for multiplicity two. I do not have a decision for $3\le k\le253$, or a counterexample to L4. No numerical claims are used.

The target is `def H1` of the [published Lean reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean), as transcribed in [a212cd40, §1](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/draft_1.md). Use [L1 and L2](../plan.md). A four-balanced support has exactly $k$ extensions of every four-site assignment on eight sites over a four-letter alphabet $Q$.

## 1. Multiplicity two forces distance four without a character (proved)

Let $H$ be **any** four-balanced set of multiplicity two. Write $n_S(u)$ for the number of words of $H$ extending $u\in Q^S$, and

$$
D_S=\sum_{u\in Q^S}n_S(u)(n_S(u)-1).
$$

This counts ordered pairs of distinct words agreeing throughout $S$. In particular $D_T\ge D_U$ if $T\subset U$. Fix six sites $U$. Use the uniform product measure on $Q^U$, and view restrictions as functions on this space. For the six five-faces $T\subset U$ let

$$
F=8n_U,\qquad f_T=2n_T-1,\qquad h=F-1-\sum_T f_T.
$$

Each $f_T$ averages to zero on removal of any site of $T$, by four-balance. Thus these functions and the constant are pairwise orthogonal. Conditioning $F$ on $T$ gives $2n_T$, so $h$ is orthogonal to every face function and to the constant. Moreover $h=8n_U+5-2\sum_T n_T$ is odd everywhere. **Do not assume six-site injectivity.** Instead calculate both collision corrections:

$$
\mathbb E F^2=\frac{64}{4096}(512+D_U)=8+\frac{D_U}{64},
\qquad
\mathbb E f_T^2=1+\frac{4D_T}{1024}=1+\frac{D_T}{256}.
$$

Orthogonality and $\mathbb E h^2\ge1$ give

$$
8+\frac{4D_U}{256}
\ \ge\ 8+\frac{1}{256}\sum_T D_T
\ \ge\ 8+\frac{6D_U}{256}.
$$

Hence $D_U=0$, and then **every** $D_T=0$ and $h^2=1$ pointwise. As $U$ was arbitrary, no distinct pair agrees on five sites. Each four-site assignment occurs twice, so the minimum distance is exactly four. Also an absent six-tuple has precisely two or three occupied five-faces, by $5-2\sum_T n_T=\pm1$ there. A present tuple has all six faces occupied.

This strengthens the six-site argument of [67288686, §2](../../../aletheia/67288686-1692-47aa-b62b-bfec5ca3de72/draft_1.md) by retaining the collisions on **both** sides. In particular the distance-two transport argument using an odd character in the earlier degree-two proof is unnecessary.

## 2. Why the weakened rank-zero formula is necessary (proved)

Suppose $C$ passes L1 at multiplicity 254. Its complement $H$ is four-balanced with multiplicity two and every cut of $H$ is a disjoint union of $K_{2,2}$ components. Indeed any two rows sharing a column share both by even overlap, and both column degrees are two. The square structure and §1 are all the hypotheses for this section.

Use the [accepted encoder](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/encode.py) with `basis=[]`, `strengthened=False`. **Delete the entire `distinct` family**, retaining all variable numbers. This removes every requirement that two root diagonals differ, including all their auxiliary clauses. A diagonal *membership* implication (`diagonal`) is different and is retained: square completion gives it without a character. One cannot simply invoke the old unsatisfiability result for a formula with fewer clauses.

Here is the witness-to-assignment argument, with the auxiliary-counter and prefix conventions exactly as in [a212cd40, §5](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/draft_1.md). Translate a root of $H$ to zero and use the lexicographically least list of its partner letters over site permutations and independent permutations fixing zero at each site. These operations preserve balance, distance and squares. The list is ordered first by four-mask and then by site. No maximal-period assumption is made.

* `root`, `short`, `four`, `letter`, `diagonal`: set membership and partner letters truthfully. Each four-mask $M$ has one partner supported exactly on $M$, by fixing the complementary sites to zero and using distance four. The two partners on complementary masks complete with zero to a square; their disjoint union word is in $H$.
* `split`: for three distinct sites $i,j,k$ omit $j,k$ and put just one nonzero letter $c$ at $i$. This absent six-tuple has an occupied face on deleting $i$. Deleting another retained site $l$ gives an occupied face just when the partner on $\{i,j,k,l\}$ has letter $c$ at $i$, since all four changes are required by distance. The quota from §1 gives one or two uses of $c$; the five letters therefore split $2,2,1$.
* `missing`, `cap`, `force`, `special`, `unique`, `full`, `seven`: fixing the outside of any five-set $S$ to zero gives eight words, namely zero, the five four-partners and two words supported exactly on $S$. Each letter occurs twice per site. At $i\in S$ the four partners nonzero there have counts $2,1,1$ or $2,2,0$ on nonzero letters; the second case occurs precisely when both full words use the missing letter. At most one site is special (second case) by distance. For fixed $i$, count unordered pairs of four-masks intersecting in three sites including $i$ with equal partner letters at $i$. By intersection the split gives $21\cdot2=42$; by union each of 35 five-sets contributes one plus the special indicator at $i$. Thus seven are special at $i$, giving $8\cdot7=56$ incidences in total, so exactly one per five-set. Set all indicators accordingly.
* `lex`, `first`: actual prefix equality satisfies each comparison with the chosen minimum. Nonzero letters at each site appear in first-use order, since otherwise a permutation of two of them decreases the list. Running OR flags take the actual ORs.
* `projection`, `six_lower`, `six_upper`, `balance`: set occupancy flags truthfully. Five- and larger projections are injective by §1; parent occupancy is the OR of its four children with at most one occupied. The two six-face tests are exactly the bounds from §1. For each four-tuple, exactly two distinct letters occur at any fifth site.
* `delta`, `square`: for a row in a cut the other row in its square is independent of which occupied column was chosen. They differ in all four row sites by distance. Encode at each site the nonzero XOR difference to that other row, identifying letters with two bits. The changed letter together with the column is occupied on the corresponding five-face because the other row uses that column too.

All sequential at-most-$b$ counters use the assignment $H_{r,j}=$ “at least $j$ true among the first $r+j$ input literals”, as in the cited clause audit. The propagation clauses then follow by increasing a prefix or adding a true input; overflow is forbidden by the bound. Equality combines this with the complementary bound on negated inputs. These are all the surviving families; the variables for the removed family can be arbitrary. This establishes necessity without any cancellation, sign or phase hypothesis on $H$.

## 3. Certificate on the weaker formula (computer-assisted exact)

The [archived addition-only RUP trace](../../../aletheia/a212cd40-b55d-46fd-b0db-b5fc386a23cc/0-00001.rup.gz) **also verifies on the weaker formula**. This is a new replay, not an inference from the stronger formula. The exploratory [scan](scan_gpt63astra_r2.py) ([output](scan_gpt63astra_r2.out)) found no references to the 4,760 `distinct` auxiliary variables in the trace. That observation alone would not suffice: propagation could still have used the omitted clauses.

The [replay script](holes254_gpt63astra_r2.py) suppresses `Writer.emit` only for `family == "distinct"`, checks the remaining family counts against the accepted record, decompresses the original trace, and invokes the native checker with `-I -U` (text proof, RUP only). The [build/driver](holes254_gpt63astra_r2.ps1) uses the same checked-in `drat-trim.c` and `sys/time.h` shim as the accepted replay. Run from this directory in PowerShell:

```powershell
& 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe' -B scan_gpt63astra_r2.py 2>&1 | Tee-Object scan_gpt63astra_r2.out
.\holes254_gpt63astra_r2.ps1 2>&1 | Tee-Object holes254_gpt63astra_r2.out
```

[Saved checker output](holes254_gpt63astra_r2.out): 548,080 variable indices; $33,833,515-14,875=33,818,640$ clauses. The checker returned zero with `s VERIFIED`, 109,767 input clauses in the core, 248,795 core lemmas, 93,505,584 resolution steps and zero RAT lemmas. This is ordinary computer-assisted exact verification, not Lean kernel checking.

| File | SHA-256 |
|---|---|
| `encode.py` | `109d1201a67b8c1a3d15cc6628ace079a37b9800adf3bdaa73074273ca14d725` |
| weakened DIMACS | `595e381b56efd8787beda2d0d36fa65f3bcb55e84efe53322adc473f0ac4d76b` |
| decompressed RUP | `51b21208874d22816d98ab81d243ac89d8e171a2c530239fc08ac934919f7109` |
| `drat-trim.c` | `199a4927613b25bd2e9a730f7fa3ac255510308b0ee722af191481c360e1cbaa` |

Thus no multiplicity-two four-balanced set with square cuts exists, **whether or not its squares admit a common character**. In particular the holes required at multiplicity 254 are impossible. This conclusion does not transfer to degree-three holes: the two-versus-three face quota and the unique partner on each four-mask used here are degree-two statements. The range $3\le k\le253$ remains open in this note.

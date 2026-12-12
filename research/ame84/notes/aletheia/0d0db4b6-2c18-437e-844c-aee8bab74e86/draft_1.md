# The 512-word branch of AME(8,4): a ten-word phase exclusion beyond the two parity graphs

## Corrections carried forward

In the preceding `8b1a2379-587b-4fb2-99ec-b67fcb4221b4` draft 2, read Lemma 6 and its status table as corrected in that folder's `review_2.md`:

- There are **11 unmarked six-word types** up to site permutations and independent symbol permutations. **Nine** violate the four-site fibre bound. The counts 28 and 45 are for cut-marked, respectively unrooted and rooted, witnesses. The 428,295 labelled records use one marked reference pair *per difference set*, not a single fixed pair.
- The two surviving types are **diagonal phase obstructions**. The seven-active-site type $\tau_7$ has six internal distance-three pairs; it is not twin-free. The eight-active-site type $\tau_8$ has no internal distance-three pairs. Neither local configuration is asserted to occur in an actual 512-word support.

## Result and hypotheses

**Main claim.** In a support satisfying (S), avoiding $\tau_7,\tau_8$ removes **every** odd-cycle obstruction in the diagonal graph, not just its triangles. But neither diagonal parity nor partner-transport parity detects the following new **local** obstruction: ten specified words force eighteen words on which nine rectangle phases sum to a contradiction. Both parity graphs on the eighteen words are matchings. The ten-word exclusion is valid for unrestricted complex phases, without (H_d3), symmetry, or additivity. It does **not** show that any of the three patterns is forced globally.

Separately, four-site uniformity and the reviewed two-coset projection no-go bound the number of support words in **any** order-256 subgroup coset by 224 (§4), even if the remaining words are arbitrary.

Notation and trust base:

- **(S):** $C\subseteq\{0,1,2,3\}^8$ has 512 words. Every four-site projection takes every value twice; the bipartite graph between the two halves of each balanced cut is a union of $K_{2,2}$ blocks. The **fibre cap** alone means at most two, not exactly two. In (S), three corners of a rectangle on a balanced cut force the fourth.
- **(P):** with $\phi:C\to\mathbb R/\mathbb Z$, every block with diagonals $\{a,b\},\{c,d\}$ satisfies $\phi(a)+\phi(b)-\phi(c)-\phi(d)=1/2\bmod 1$. Both signs of that equation are equivalent. By the reviewed 512-word reduction, (S) and (P) together are equivalent to existence **on that support**; equal nonzero moduli suffice.
- **(H_d3):** minimum distance at least three. The saved board brief describes a phase-dependent Lean proof for AME supports. It was not rechecked here and is **not** assumed to follow from (S). Only §3 uses it as an extra hypothesis. The explicit patch in §2 has distance four by direct inspection, not by appeal to the board.
- Sources read first: `notes/prior_work_board.md`, `notes/board_prior_notes_2026-12-10.txt`, `notes/findings.md`, and the reviewed Aletheia drafts. Board claims are not proofs here. We do not assume that the number of distance-three neighbours vanishes.

## 1. There is no independent longer diagonal odd-cycle obstruction

A pair of words defines its **box**: on the $k$ sites where they differ take the two symbols that occur; off those sites fix the common symbol. In that box use binary labels on the active sites. Each unordered pair differing on all $k$ sites is a mask modulo complement; call it an *intact pair* if both words belong to $C$. The vertices of the simple diagonal graph are these pairs (unused pairs can be kept as isolated vertices). Different boxes do not interact. Two distinct pairs have an edge exactly when their split of the active sites has both sides of size at most four: pad the sides by inactive sites to obtain a balanced cut. The four words are then a rectangle, hence a block under (S). Several cuts realizing the same edge do not change bipartiteness.

**Proposition 1 (fibre cap; (S) to interpret the edges as blocks).**

| Active sites | Structure sufficient to describe all triangle-free cases |
|---|---|
| $k\le6$ | At most two intact pairs per box. |
| $k=7$ | Any three intact pairs form a $\tau_7$ triangle. Avoidance is exactly at most two intact pairs. |
| $k=8$ | Split the intact pairs by parity of their masks (complement preserves parity). In each parity class the graph is a complete graph minus a matching. Avoidance of $\tau_8$ is exactly that each class has at most two parts, where a part is a nonadjacent pair or a remaining singleton. There are no edges between classes. |

Thus, in (S), **the diagonal graph is bipartite if and only if $C$ avoids $\tau_7$ and $\tau_8$**. In particular any longer odd cycle has a triangle among its vertices; searching for longer diagonal odd cycles does not strengthen these two exclusions.

*Proof.* Take any **three** distinct intact pairs, not necessarily adjacent. By swapping the two binary labels at some sites, take representatives $0,a,b$. Partition the $k$ active sites into four cells by the bits of $(a,b)$. A triple selecting one word from each pair agrees on the $8-k$ inactive sites and on exactly one cell, and every cell is attainable. The fibre cap therefore gives each cell size at most $k-5$. (Triples selecting both words of a pair agree only off the active sites.) In particular $k\le6$ is impossible, since $4(k-5)<k$. For $k=7$ the cells must have sizes $(1,2,2,2)$; all three splits are $3+4$, giving all three edges.

For $k=8$ edges are exactly the $4+4$ splits. In a triple of the same parity the weights of $a,b,a\mathbin{\mathrm{xor}}b$ are even. The four cell sizes therefore have the same parity, total eight, and are at most three. The only options are $(2,2,2,2)$ (three edges, type $\tau_8$) and $(1,1,3,3)$ (two edges). In particular no vertex can have two non-neighbours in its parity class. This proves the matching-complement description, including classes of size zero, one or two. Selecting a vertex from each of three distinct parts gives a triangle, while at most two parts give a bipartite graph. This reasoning applies also to the vertex set of a cycle. $\square$

The matching exception is real **locally**, without (H_d3). In a binary eight-site box take the eight masks spanned over $\mathbb F_2$ by `11111111`, `00001111`, `00010001`. They satisfy the fibre cap and every triggered rectangle implication. Their full-distance box graph is a four-cycle rather than a matching. The patch has minimum distance two; it is not an (S) example.

## 2. A nine-rectangle obstruction which neither parity graph sees

**Proposition 2 (ten-word exclusion).** No $C$ satisfying (S) and (P) contains the ten **bold-ID** words below, or their images under site and local symbol permutations. It is not necessary to posit that $C$ is additive or that it has minimum distance four.

| ID | word | ID | word | ID | word |
|---:|:---|---:|:---|---:|:---|
|1|`10111001`|7|`23121000`|**13**|`03201023`|
|2|`03210031`|8|`13212003`|**14**|`02121031`|
|3|`02322130`|9|`10210121`|**15**|`12222123`|
|4|`23220120`|**10**|`00301120`|**16**|`10312100`|
|5|`12302203`|**11**|`02300231`|**17**|`23300200`|
|**6**|`20101223`|**12**|`22122233`|**18**|`20110231`|

Here is the entire integer certificate. Sites are numbered 1 to 8 from the left. For each row the first pair and the second pair are opposite diagonals on the indicated cut, not sides. The listed cut side is where the first word of the positive pair differs from the first word of the negative pair.

| row | cut side | positive IDs | negative IDs |
|---:|:---:|:---:|:---:|
|1|1457|13,16|8,10|
|2|3456|17,14|7,11|
|3|2457|10,12|3,6|
|4|3567|9,7|1,4|
|5|2346|11,8|2,5|
|6|1247|1,3|14,16|
|7|1236|2,6|18,13|
|8|3467|4,5|17,15|
|9|2458|15,18|9,12|

*Support step, (S) only.* Starting with IDs $\{6,10,11,12,13,14,15,16,17,18\}$, apply rows $1,2,3,6,7,5,8,4$ in that order. The three known corners force, respectively, IDs $8,7,3,1,2,5,4,9$. No assumptions about other words enter this step.

*Phase step, (P).* All nine rows are now blocks, since their four words occur and the fibre degree is two. Add their equations with the signs in the table: **each ID appears once positively and once negatively**. The left side is zero and the right side is $9/2=1/2\bmod1$. This proves the exclusion. In particular the clause deleting the ten-word seed is sound on (S)+(P), **not** a support-only clause. $\square$

**Why it is a different obstruction.** On the eighteen physical words the distance histogram (unordered pairs) is $\{4:48,5:24,6:33,7:30,8:18\}$. Directly checking all 35 cuts gives the fibre cap, no missing fourth corner of any triggered rectangle, and exactly the nine displayed blocks. The diagonal graph has nine disjoint edges; the ordered partner-transport graph has 36 disjoint edges. Neither has a cycle of any length. In particular no $\tau_7$, $\tau_8$, or odd twin-transport cycle occurs *inside* the patch. It is the **individual word phases shared across different edges**, not shared diagonal-pair or transport-pair vertices, that cause the contradiction. A full (S) extension avoiding the other obstructions has **not** been exhibited.

**Seed size, with a precise scope.** Ten is optimal for generating these eighteen words from a subset of themselves by three-corner closure alone. In $\mathbb F_2^{18}$ take one formal basis vector per word and quotient by the nine unsigned four-word incidence rows. They have rank eight (`check_patch.py`), leaving dimension ten. Each implied fourth corner is the sum of the other three in that quotient. The patch is closed, so this procedure cannot leave it and come back via other words. A generating seed must span the quotient. This does not claim global minimality among phase certificates or among deductions using the full OA conditions.

## 3. What an avoidance argument would still have to rule out

Here only, **assume (S)+(H_d3)**. All different pairs of intact vertices in the same full-box parity class are adjacent: a nonedge would give an internal distance two (the two distances are $2,6$). In a seven-active-site box the two internal distances between different pairs are necessarily $3,4$. Thus avoiding $\tau_7,\tau_8$ makes the entire simple diagonal graph a matching plus isolated vertices. Equivalently, no word can have the same opposite word at distance seven or eight on two different cuts. A split at distance seven or eight fixes the cut uniquely; at distance six different cuts can mark the **same** block, so they must not be used in that collision test.

There is a numerical reason that simple pigeonholing at an untwinned word does **not** force $\tau_8$. Suppose $x$ has no distance-three neighbour; other words are allowed to have twins. The two partners of $x$ on each cut differ from it in exactly four sites, and the block opposite differs in all eight. If $\tau_8$ is absent these 35 opposites are distinct. **Exactly six other full-distance words remain**, and at every coordinate they take each of the three symbols other than $x_i$ twice.

To see this last assertion, fix $i$ and $b\ne x_i$. Count full-distance words with symbol $b$ by inclusion–exclusion on agreements on the other seven sites. The terms of orders zero through three total
$$128-7\cdot32+21\cdot8-35\cdot2=2$$
by the OA counts. No candidate can agree with $x$ at five sites, by the hypotheses at $x$. The fourth term therefore counts once each distance-four partner carrying $b$ at $i$. There is one partner in each four-site direction, and the directions containing $i$ occur once each among the 35 cuts. The opposite word copies that partner's $i$-symbol. Subtracting these distinct opposites leaves precisely two words with $b$. Summing over $b$ gives six, not a forced collision. If all words have no twins, the unused full-distance pairs consequently form a six-regular graph with this symbol balance at every vertex. This is a necessary residual structure, not a construction or a conclusion about (S) alone.

## 4. A separate support-only pruning rule for additive pieces

The local certificate was found in a **partial** 256-word binary-additive array. One must not assume that such a half-array can be extended to (S). In fact the reviewed projection no-go gives a stronger quantitative restriction.

**Proposition 3 (OA only; no phases, no (H_d3)).** For any product of per-site groups $\mathbb Z_4$ or $\mathbb Z_2^2$, any local symbol labellings, and any coset $B$ of an order-256 subgroup, an index-two $\mathrm{OA}(512,8,4,4)$ has $|C\cap B|\le224$. In particular the union of two 256-word cosets, even of different subgroups, cannot form an (S) support.

*Input:* `nogo-index12/draft_2.md` §3, B2/B3 and its referee report. The proof there excludes a union of two cosets of the **same** order-256 subgroup with all four-site projections surjective; it uses only projections, not phases or even $K_{2,2}$. Its mixed cyclic-site subcase includes a reviewed exhaustive computation. We use that stronger proof premise, not just the headline about AME.

*Proof.* Translate to $B=A$ a subgroup. If some four-site image of $A$ has size at most 64, at most 128 words of $C$ lie in $A$. Otherwise each image is full or has index two. For each index-two image, lift the nontrivial character of its order-two quotient to the whole product $G$; write $L$ for the set of these characters. They are trivial on $A$ and supported on at most four sites. There is no $s\in G$ with $\chi(s)=-1$ for every $\chi\in L$: otherwise $A\cup(A+s)$ projects surjectively on every four-set, contrary to the input. If $L$ were empty, $A$ itself would already be an excluded index-one OA.

The binary span of $L$ has rank $r\le8$ because its characters factor through $|G/A|=256$. Every sign assignment on a basis from $L$ is realized by evaluation at some $s$: a proper evaluation image in $\mathbb F_2^r$ would give a nontrivial dependence of those characters. Assign all basis signs $-1$. Some other $\chi\in L$ must evaluate to $+1$, so it is the product of an even number of basis members. This gives an odd list of $\ell\le r+1\le9$ distinct nontrivial four-local characters with product identically $+1$; $\ell\ge3$.

Each listed character takes sign $+1$ on exactly 256 words of $C$ by four-site uniformity. Words of $C\cap A$ contribute $\ell$ positive signs each, and every other word contributes at least one, since an odd list cannot consist entirely of minus signs with product $+1$. Thus
$$256\ell\ \ge\ \ell|C\cap A|+512-|C\cap A|,\qquad
|C\cap A|\ \le\ 256-\frac{256}{\ell-1}\ \le\ 224.$$
This excludes a large additive *piece* with no algebraic restriction on the other words. It asserts no sharpness. $\square$

## Evidence, reproduction and remaining gap

Run in this directory in PowerShell, with the supplied interpreter. The verified output is saved in `checks.out`. All three scripts use exact integers, one process per script, no SAT or SDP. No target CNF was built or solved.

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\check_boxes.py
& $py -B .\check_patch.py
& $py -B .\half_search.py
```

- `check_boxes.py` enumerates **all** triples of intact pairs through one normalized pair per fixed box size, without assuming the edges exist. At seven active sites the fibre-compatible counts by edge number are `{3:315}`. At eight they are `{0:840, 1:2520, 2:840, 3:315}`. These are labelled counts through the reference pair in a single fixed box, not orbit counts. The script also checks the corrected 11/9 orbit count and the local four-cycle.
- `check_patch.py` is a stand-alone verifier, independent of the discovery method. It rebuilds every row, column, forced corner and diagonal of the eighteen literal words; checks integer cancellation, the forcing chain, and the binary rank. No solver verdict is required for Proposition 2.
- `half_search.py` optionally reproduces discovery: a seeded search for a partial array, then the prior draft's exact integer echelon routine on **576 rows by 256 columns**. A first dependence uses 15 of the 16 rectangles on its 30 words; combining relations on those words extracts the nine displayed blocks on eighteen words. The script also verifies an $\ell=3$ character certificate for this particular parent, so at most 128 of its 256 words can occur in an index-two OA. The parent is neither an (S) witness nor a phase solution. No conclusion relies on the absence of results in a search.

**Gap.** Existence of (S) alone is open. An (S)+(P) candidate must obey the box occupancies in §1 and avoid every site/symbol image of the ten-word seed; its four-site uniformity also implies the coset bound in §4. These filters are not sufficiency tests for (P). To settle the branch one still needs either an actual support with a solution of all 4,480 phase equations, or a proof that every full support fails (P) (possibly already because no such support exists). The local patch does not prove or disprove universal forcing of $\tau_7$ or $\tau_8$. It does show what longer diagonal-cycle searches cannot add, and gives a new signed certificate to test when both six-word obstructions are absent.

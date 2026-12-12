# The 70-word star in the 512-word branch

**Result.** Yes, a collision-free $(8,4)$ star can pass the simultaneous support-only completion test at all eight twins. Example B below has 118 distinct words, avoids both six-word types and the ten-word seed on those words, and even admits exact signs on all 155 internal cut-marked squares. Nevertheless, three words of its **bare 70-word star** force an overfull fibre in any (S) extension. Example A passes with only 110 physical words for the same 118 labels. Example C has a three-corner-closed bare star; exhaustive testing rules out **every** (S) extension of that particular star. These results answer the proposed local test, not the global existence question.

## Corrections to `ad81df6b/draft_2.md` (its `review_2.md` governs)

The changes below supersede the corresponding statements in the earlier draft. Both earlier files are preserved as reviewed.

1. **Star scope.** Write (S) for a 512-element set in $\{0,1,2,3\}^8$ with exactly two words in every four-coordinate fibre and all balanced cut graphs disjoint unions of squares. Write (H_d3) for minimum distance at least three. In (S)+(H_d3), at an $(r,q)=(8,4)$ center (eight triple directions, four disjoint pairs), the center, eight twins, 30 four-site partners and four six-site opposites give 43 distinct words. There are another 24 distance-seven and three distance-eight **slots**. If $\delta_j$ counts slots beyond the first per distinct opposite at distance $j$, the star has $70-\delta_7-\delta_8$ words. Under avoidance of **both** six-word diagonal triangle types $\tau_7,\tau_8$, these two excesses vanish: at seven active sites a repeated opposite gives a triangle, and at eight sites the nonadjacent same-parity exception has internal distance two. A complete exclusion of the 70-word shape would apply to (S)+(H_d3)+both avoidances, hence to (S)+(P), **not** to (S)+(H_d3) without the avoidances. (P) means one word phase in $\mathbb R/\mathbb Z$ per physical word, with signed diagonal sum $1/2$ in each square.
2. **Physical-word semantics.** The 24 new zero-side words have different zero masks across classes and must be three distinct contexts within each class. Forced nonzero-profile slots may represent the same physical word across classes or a full-distance star opposite. Use **set union**, not a universal all-different constraint; two labels for the same word consume only one place in any fibre and get one phase. Distinctness of the 70 central star words is justified above, not a generic rule for the extension.
3. **Corollary 1, corrected status.** Under (S)+(P), Theorem 1 proves (H_d3) (the ordered transport graph is bipartite); the seven-shape list and existence of a center of one of the four smaller shapes use the phase-dependent twin cascade, not just (H_d3). The mean bound $\bar r\le 14/3$ needs only (S)+(H_d3); the general unused-neighbour identities in `0d0db4b6/avoidance_residual.md` need only (S), retaining their repeat corrections. These statements have different hypotheses.
4. **Earlier computation.** `construct_E1` stopped on SAT call **162** after adding blockers after calls **1–161**. `construct_EK` eliminated the **95 and 125 cut-marked** rows of E2 and E3 *after* solving the respective SAT models. They represent 74 and 100 distinct block equations; repetition up to sign does not change solutions mod one. E1 has 35 marked rows and 31 distinct blocks. The 24 unused-neighbour bounds are upper bounds for currently present words **at the center**, not full degrees attained by the patch. Globally, 4,480 means cut-marked equations. No negative solver result in that draft eliminates a shape.
5. **Theorem 4 wording.** Write the four partner supports as $A_i\cup B_j$ on the two cut sides. Its disjoint cases are: $|A_1|=1$ or $3$ (distance two); $|A_1|=2$ with at least one of $A_1\cap A_2,B_1\cap B_2$ nonempty (distance at most three); $|A_1|=2$ with both intersections empty ($\tau_8$). The predicates are disjoint, not the numerical distance bounds.

## 1. Why all 24 nonzero-profile slots are forced in this shape

Relabel the center to $x=0^8$. Its star $W$ is the union of the 35 squares through $x$. A **partner varying $V$** is the other word in the fibre fixed to zero on $V^c$. It is unique for each four-set $V$. Fix a distance-three twin with support $D$ and pattern $p$ there, and put $E=D^c$. Write $U_0,U_p$ for the sets of five-site contexts over $E$ occurring with the two respective $D$-patterns. In these coordinates the twin pair has common context $0^5$.

**Component lemma (support only).** In any (S) extension, each $U$ has eight distinct contexts, exactly two of each symbol per column. On $U_0$ join contexts that agree in any column. Each column induces a perfect matching; every component therefore has even cardinality. A two-vertex component is impossible: its vertices would agree in every column and be identical. Three-corner closure on $D\cup\{e\}$ transports membership of $U_p$ across each matching edge in column $e$. Thus if the zero context has at least four distinct neighbours, its component has at least five vertices and must contain all eight (the complement cannot have size two). It follows that **$U_0=U_p$**. No colouring or phase argument was used.

At an $(8,4)$ center the eight triple supports meet pairwise in at most one site by the fibre cap. Their disjointness graph is four edges (all 840 labelled packings form one site-permutation orbit). Each $D$ has a unique disjoint triple $D'$. In $U_0$, the mates of $0^5$ for the five columns are the $D'$-twin (two zero positions) and the three partners supported on $E\setminus\{e\}$ for $e\in D'$. These four are distinct. With $0^5$ they give exactly the five known contexts: a further star word zero on $D$ would have weight at most five, and the remaining star words have no such support. All five are also known on the $p$-side from the central squares. A further zero-side context must be zero-free: a zero in column $e$ would be a third word in the already full $D\cup\{e\}$ zero fibre.

Consequently, exactly three new zero-free contexts must be chosen at each $D$ and **all three** transported. This upgrades the general partial-transport test (prior Proposition 5) at this particular shape. It proves equality of the two context sets, **not** bipartiteness or Latin halves. More generally, if $d_{\min}\ge3$ and a direction has $k$ disjoint directions at the root, the five zero matches have $5-k$ distinct neighbours: exactly the disjoint twins give double matches, and no context other than zero has three zeros. Thus the same equality holds at directions of degree zero or one, without (P). The fixed-literal application below needs only the observed four neighbours and (S), not a global distance assumption.

## 2. A positive joint test, with physical certificates

Take the named triple packing of `ad81df6b` (zero-based sites):

```text
012 / 357     034 / 167     056 / 247     145 / 236
```

The slash joins each disjoint pair. Assign one nonzero ternary symbol to each active site of each twin and each of the 30 long (weight-four) partners; the center and the cut opposites are then determined. For the extension add three five-symbol contexts per class. Test their **simultaneous union**, not eight independent counts. A partial set passes if all its four-fibre sizes are at most two, the eight paired classes have the prescribed column counts, and the 70 center slots are saturated. Here we also verify distance at least three, absence of the two six-word types *throughout the present set*, and the 24 unused-neighbour bounds at the center. No self-closure of the partial set is required.

**Compact literal data.** For these examples only, let $g$ act by moving site $i$ to $(1,5,4,2,0,6,7,3)_i$. Rotate the six partner representatives in a row by all eight powers of $g$; their orbits have sizes $8,8,8,8,4,2$, giving all 38 partners. Add the center and the union of the two partners' nonzero entries on every cut (the opposites). To this 70-word set add both `000` and the $012$-twin's prefix followed by each listed context on $34567$, and all their rotations. Take set unions. `fixed_star.py` checks this description against the literal files.

| Example (word file) | Partner orbit representatives | Three contexts at $012$ |
|---|---|---|
| A (`symmetric_words.json`) | `00003223 00010301 00022013 00032330 00201210 03033030` | `13112 21232 31121` |
| B (`latin_words.json`) | `00001333 00012012 00023120 00030201 00201210 03033030` | `13311 22223 31132` |
| C (`closed_words.json`) | `00002111 00020301 00032230 00033013 00301310 02022020` | `11122 13323 21232` |

| Check on the joint patch | A | B | C |
|---|---:|---:|---:|
| Physical words (118 labels) | 110 | 118 | 118 |
| Minimum distance / maximum four-fibre | 3 / 2 | 3 / 2 | 3 / 2 |
| Complete paired eight-context classes | 8 | 8 | 8 |
| Distinct internal blocks / cut marks | 159 / 163 | 127 / 155 | 119 / 155 |
| Diagonal triangles (either six-word type) | 0 | 0 | 0 |
| Original ten-word seed or four newer forcing seeds present up to relabelling | none | none | none |
| Unused full-distance words present at root, out of 30 | 16 | 24 | 24 |
| Exact phases for **present** blocks | no | yes | no |
| Distinct missing corners in one synchronous closure round | 45 | 100 | 40 |
| Overfull fibres after that round | 260 | 584 | 160 |

- In A, eight physical words each have two labels. For example `11131213` supplies a transported context in **both** the `10031000` and `00101003` twin classes. A blanket 118-word distinctness requirement loses this positive solution to the local test.
- `audit_words.py` checks all 70 projections and all 35 cuts, building block diagonals from their four actual corners. It scans the resulting diagonal graph for triangles, not just for repeated opposites at the center. The unused-degree formula under the corrected hypotheses is $6+4r-2q=30$; the exact per-symbol capacities are $2+4a_3(i,b)+F_x(i,b)$, where $F_x$ counts weight-four partners whose other side is short. The code counts currently present unused words against those capacities; it does not pretend the unfilled degrees have been realized.
- **Phase certificates are separate.** In B the 29 words in `audit_words.py:HALF` take phase $1/2$, the other 89 phase zero. Every internal square contains an odd number of these 29 words, which verifies the signed equations mod one. In A the contexts `00000,03223,22013` over prefixes `000,113` give three transport edges; in C use `00000,02111,20301` over `000,123`. Each context pair agrees in a column and the two prefixes occur for all three contexts, already in the bare star. The differences $\phi(p,a)-\phi(0,a)$ would change by $1/2$ three times around a cycle. These obstructions do not require a diagonal triangle. We make **no** inference of ten-word-seed avoidance for an open patch from solvability of its present rows.
- **Direct seed test.** Instead, `check_seeds.py` compares the literal bold seeds in the two predecessor drafts to the **physical sets** A, B and C. For an ordered tuple of candidate images, record, in each column, the partition of the row indices by equality of symbols. The unordered multiset of the eight partitions is a complete invariant for this ordered tuple: pair equal partitions by a site permutation, then extend the induced bijections of used symbols to four-symbol permutations. The search branches over all target word images with the required distances to preceding images; a prefix with a different partition multiset cannot extend. For B and the original ten-word seed the surviving prefix counts are $118,1168,1008,104,32,0$; no image exists. All fifteen seed/patch tests are negative under this exhaustive *containment* check, and relabelled positive controls succeed for all five seeds (`seeds.out`). This says nothing about seed images using words outside the given patch.

**Support-only exclusions for A and B.** The following certificates use only the bare star, so changing the completion cannot repair either one. In each row the first word agrees with the second on the listed cut side and with the third on its complement. (S) forces the fourth; the indicated four-site fibre already contains the last two words.

| Bare star | Cut side | Three corners | Forced | Overfull side | Two existing words |
|---|---|---|---|---|---|
| A | 0134 | `33020030 33320112 03033030` | `03333112` | 0124 | `03303020 03313321` |
| B | 0345 | `21211212 20311223 31202312` | `30302323` | 0123 | `30300303 30303010` |

## 3. Exhausting *all* completions for bare star C

**Claim.** C's bare star is already three-corner closed (63 distinct blocks, 67 cut marks). Among *all* choices of its 24 missing zero-side contexts there are exactly two simultaneous cap-compatible completions including the forced $p$-side words. Exactly one has minimum distance three. **Neither can occur in an (S) support.** This is a complete exclusion of one specified physical star, including nonsymmetric extensions; not of a packing or shape.

**Exhaustion and completeness.** The component lemma forces both prefixes for each new context. At $D=012$, subtract the five present contexts' column multiplicities from the required two of each symbol. Permuting each missing column multiset among three temporarily labelled rows gives respectively $3,3,6,3,3$ orderings. Sort the three resulting five-symbol rows and reject equal rows: **81** unordered candidates. This covers all contexts over the allowed alphabet, not just Latin or rotation-invariant ones. On the fixed star, 32 pass the cap after adding the zero-prefix words, and exactly four pass after adding both prefixes:

| Choice | Three missing contexts |
|---:|---|
| 0 | `11122 13322 21233` |
| 1 | `11122 13323 21232` |
| 2 | `11123 13322 21232` |
| 3 | `11322 13132 21223` |

The bare star alone is $g$-invariant and $g$ cycles its eight directions. Thus the complete menu for $g^jD$ is the rotated four-element menu, **but the choices at the eight directions are independent**. The resulting measured joint search has $4^8=65{,}536$ vectors. `fixed_star.py` checks the cap incrementally, counting a shared physical word only once. There is also a short way to verify why only two vectors survive. The compatibility matrix for choices at $D,g^kD$ (cap of the bare star plus the two chosen classes) has these rows:

| $k$ | rows 0,1,2,3 (column order 0,1,2,3) |
|---|---|
| 1 | `1111 0100 0100 1001` |
| 2 | `1011 1111 0000 0000` |

The zero rows at offset two exclude choices 2 and 3 at **every** position. At offset one, a 1 must be followed by a 1, so only all-0 and all-1 remain. Both pass the full cap, not just the pair tests. Their respective minimum distances are two and three; the latter patch is C in §2.

**Why there is no (S) extension even without (H_d3).** For each of the four paired options at $012$, add its six words to the bare star, then add all missing corners forced from those words and the star in one round. **Only option 2** keeps the four-fibre cap. Yet its offset-two row is zero. Equivalently, the union of the eight individually forced choices already overfills 16 fibres; for example `22203010`, `22213133`, `22223311` all project to `2223` on $0124$. No additional word can repair a third distinct entry. This second exclusion needs no phase, minimum-distance filter on new words, or symmetry of the putative full support.

## 4. What was built and solved

`search_star.py` starts with 264 ternary symbols ($8\cdot3+30\cdot4+24\cdot5$), one-hot Boolean variables, and 118 coordinate-expression slots. The only symbol naming in its symmetry-unrestricted version is to name the first active token at each site 1, by independent permutations fixing 0. No equality/inequality between different tokens is assumed. The center and directions are normalizations; the separate orbit check replays all 840 packings. There is no assumption of additive support.

The eight-context column constraints require exactly two of each nonzero symbol among the six active entries per column (at most two suffices since there are six). The other two entries there are zero. Equality of full-distance slots that may coincide is an **iff** of their eight coordinate equalities. A distance clause forbids six agreements unless the pair denotes one physical word. A cap clause forbids three labels agreeing on a four-set unless some two are the same physical word. Central opposites at distances seven and eight are required distinct as justified in the corrections; within a class the three distinct new contexts can be ordered arbitrarily. This encodes a necessary local test for **every** full support in the corrected regime. It does not encode the full OA, every missing rectangle, all six-word avoidance constraints away from the root, or (P); the last two local checks are performed on the literal answer. The lazy version adds actual overfull-fibre clauses. The eager version materializes all such clauses, with repeats retained in its measured counts.

All sizes below are measurements of **built** instances, printed before the first solve.

| Instance | Variables | Initial clauses | Literals | Result |
|---|---:|---:|---:|---|
| No party symmetry; structural cap clauses + lazy cap | 5,340 | 66,980 | 259,964 | stopped at 150 candidate models |
| No party symmetry; eager cap | 5,340 | 900,484 | 7,406,356 | unguided 20,000-conflict call unknown; subsequently **SAT** in unrestricted replay |
| Order-eight positive search; eager cap | 5,604 | 903,117 | 7,413,741 | A on call 1; C on call 22 with lazy bare-star closure |
| Order-eight + Latin positive search; eager cap | 5,604 | 903,237 | 7,413,861 | B on call 1 |

The order-eight symmetry, Latin option, and optional requirement that the bare star be closed are **discovery restrictions**, not WLOG. In the closed-root search a missing corner yields an implication that the recombined word must equal *one of* the existing star words of its zero mask, not a ban on the three antecedents in every extension. A restricted negative or budget stop is not used. There is a direct independent positive check: after removing all party-symmetry, Latin and closure clauses, all three literal certificates satisfy **every one** of the 900,484 eager clauses. A fresh MiniSat22 using that assignment merely as polarity hints returns SAT without assumptions. The literal projection/rectangle audits and the fixed-C exhaustion do not call a SAT solver.

## 5. Exact remaining case

- **Support feasibility:** no full (S) support is constructed or ruled out. In particular it remains open whether there is one avoiding both $\tau_7,\tau_8$ and every site/symbol image of the original ten-word seed. For (S) without (H_d3), one must retain the general collision criterion: a distance-seven repeat is forbidden; at full distance multiplicity at least three is forbidden, and a double is forbidden precisely when its other diagonal pairs are adjacent (cut halves intersect in two sites). The general unused-degree and per-symbol identities retain their $\rho$ corrections. Neither (H_d3) nor the phase-dependent small-shape alternative may be imposed on general support feasibility.
- **Next local test at an $(8,4)$ center in the corrected regime:** seek a *different* 70-word core and a joint eight-class completion whose physical union **and all its forced corners** stay cap-compatible, satisfy (H_d3), and pass both collision tests. First add all corners in one synchronous round (including corners forced by different classes together); then iterate, allowing genuinely new words. Do not require the bare star or the 118 labels to be self-closed. A, B and C all fail already at the first joint round, and all completions of their three particular bare stars are excluded. We have **not** enumerated all core symbol assignments at this stronger level. Existence of a survivor, let alone its extension to 512 words, remains open.
- **Phase realizability:** by the reviewed distance theorem, (S)+(P) implies (H_d3). Its seven possible $(r,q)$ are $(0,0),(2,1),(3,2),(4,2),(5,3),(6,3),(8,4)$; the mean bound plus the phase cascade forces at least one of the first four, **not** an $(8,4)$ center. The two diagonal obstructions, the ten-word seed, and the four newer six/eight-word seeds are necessary exclusions. For the original ten-word seed, closure forces eighteen words and nine signed rows sum to an odd half; this prohibits its occurrence in (S)+(P), not in all (S) supports. Even a full support passing these tests must still solve the entire 4,480-cut-marked-row system on 512 physical phases. Local signs in B solve only its present squares. No general AME existence or nonexistence conclusion follows.

### Reproduction

Run **from this directory**. The first five commands after setting `$py` suffice for the mathematical witnesses, including fixed-star exhaustion and seed containment; they use only the standard library. The SAT runs additionally use `python-sat` 1.9.dev25. Discovery runs write only the corresponding word file here on success.

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\audit_words.py symmetric_words.json
& $py -B .\audit_words.py latin_words.json
& $py -B .\audit_words.py closed_words.json
& $py -B .\fixed_star.py
& $py -B .\check_seeds.py
& $py -B .\search_star.py --eager --rounds 0
& $py -B .\search_star.py --eager --replay
& $py -B .\search_star.py --cycle 8 --eager --budget 35000 --out symmetric_words.json
& $py -B .\search_star.py --cycle 8 --latin --eager --budget 60000 --out latin_words.json
& $py -B .\search_star.py --cycle 8 --eager --closed-root --rounds 160 --budget 25000 --out closed_words.json
```

The `*.out` files record the measured runs. Sources read first: `notes/prior_work_board.md`, the saved board brief `notes/board_prior_notes_2026-12-10.txt`, `notes/findings.md`, and the reviewed Aletheia support work. In particular the distance and twin-class results use the mathematical arguments in `ad81df6b`, `8b1a2379` and their reviews, not the board summaries. As input controls we replayed `ad81df6b/review_2_checks.py`, its packing orbit check, and `0d0db4b6/check_boxes.py` and `check_patch.py`. No board lease, public posting, background worker, or SDP was used.

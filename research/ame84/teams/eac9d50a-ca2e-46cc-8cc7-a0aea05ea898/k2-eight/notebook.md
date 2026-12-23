# Session 1 — R2.H1, multiplicity two, eight residual subgroups

**Plan.** Use only the eight representatives from the containment corollary in `notes\aletheia\589640b1-f10e-466e-ab37-7a8572dea4aa` (below: referee). Run the reviewed filters, then bounded joint propagation, then one CaDiCaL195 at a time in increasing number of live cosets. Strengthen the predecessor formula with all-root square constraints, all six-tuple quotas, root diagonal uniqueness, five-fibre agreement counts and symmetry. This is a necessary-condition test, not a proof that a passing frame occurs. The named prior `b87da293…\k2-eight` folder was absent; used the explicitly designated `b87da293…\k2-close` implementation (including its `60b1db30…` filters, solver support and checker). No previous team states are inputs.

## Verified (exact deductions; new arguments to be refereed)

**Inputs.** Referee draft §§1–3: write letters as two bits. For an H1 support $C$ at $k=2$, four-projections have multiplicity two, hence triple fibres have eight words. Minimum distance is four, so five-projections are injective. Each balanced cut is a disjoint union of complete two-by-two squares: any two rows sharing a column share both since H1's permutation cannot fix a common column (the zero relation cannot have odd image). Each square gives an odd relation in the same integral subgroup. Translating any root to zero preserves these facts and every specified subgroup $P$ of periods. Every four-set $M$ has one weight-four partner supported on $M$ (fix its complement); complementary partners force their sum. The 35 diagonals at a root are distinct: if $a+b=p+q=t$ for two different pairs, $p+a,p+b$ are complementary and each has weight at least four, hence both four. The extra square with diagonals $\{a,b\},\{p,q\}$ gives, with the original two, three odd differences of diagonal basis sums telescoping to zero, impossible.

**Six-tuple quota and 2,2,1 (predecessor J1).** Write $n_S$ for the extension count and $F_S=4^{|S|}n_S/512$. The exact-support orthogonal components of $F_U$ on six sites $U$ follow by averaging onto subsets: constant one, zero for sizes 1–4, $2n_T-1$ on each five-face $T$, and

$$f_U=8n_U+5-2\sum_{h\in U} n_{U\setminus\{h\}}.$$

Since $n_T,n_U$ are Boolean and $\mathbb E F_U^2=8$, the six five-face components and constant use seven units, leaving one for this odd integer component. Thus it is pointwise $\pm1$. At an absent six-tuple exactly two or three five-faces are present; at an occupied tuple all six are present.

At **every** root and distinct $i,j,k$, take the five partners on $\{i,j,k,l\}$ as $l$ varies. At $i$ the three nonzero differences have multiplicities $2,2,1$ in some order. Indeed omit $j,k$ and change root letter $i$ by the prescribed nonzero difference. The resulting six-tuple is absent by distance. Deleting $i$ gives a present face; deleting $l$ gives a present face precisely when the corresponding partner uses this difference (distance forces all four changes). Each nonzero difference thus occurs once or twice and there are five entries.

**New: exactly one special site per five-set and exactly seven per distinguished site.** Translate a root to zero. For each five-set $S$, fix the outside triple to zero. The eight words are zero, five partners on $S\setminus\{t\}$ and two full-weight-on-$S$ words $u,v$. For $i\in S$, the four partners nonzero at $i$ use each nonzero letter at most twice by four-balance. They split $2,1,1$ unless $u_i=v_i$, when they split $2,2,0$ and the missing letter is $u_i=v_i$. Call this latter incidence special. Distance four gives at most one special site per $S$.

Fix $i$. Count unordered pairs of distinct four-masks containing $i$, intersecting in a triple and having equal partner letter at $i$. By intersection there are $\binom72\cdot2=42$ via J1. By union each of $\binom74=35$ five-sets containing $i$ contributes one equal pair, plus one more if special at $i$. Thus exactly seven are special at $i$. Across all sites this gives $8\cdot7=56=\binom85$, forcing exactly one special site in **every** five-set. In particular $u,v$ have distance four. Equivalently the distance-five graph on the eight words in any fixed triple fibre is 2-regular and triangle-free (apply the same statement to each root), hence an eight-cycle or two four-cycles. No phase assumption beyond the inputs is needed.

**Filters.** `filters.c` starts with possible differences $D\supseteq C+C$, invariant under $P$. Every actual difference $x$ permits a translated support containing $P\cup(x+P)$, so low weights, repeated sides or repeated diagonals there are forbidden. Require complementary sides and their diagonal available for every cut. For each $x$ retain at least one four-partner and two five-partners per corresponding mask among $y$ with $y,x+y\in D$; this follows by rooting at an endpoint. Iterate deletions. The predecessor's small-domain paired pass and rank-four fifth-period test do not trigger here (all four/five domains large, dimension at most two). `joint.c` then selects root cosets, intersects live lists with every selected translate of $D$, forbids repeated sides, checks the J1 upper bounds at all selected roots, and inserts every forced square diagonal at those roots. Full cosets are mandatory, so these tests and the $512/|P|$ cap are necessary. Branching on every live partner of a missing zero-root side covers every completion; a known opposite requires a live diagonal. Only full exhaustion is rejection; completing the zero star or reaching 10,000 nodes is open. This is the predecessor's iterative implementation, not an assumption that the subgroup is maximal.

**Formula (`close_frames.batches`).** Positive membership per full $P$-orbit, force zero, forbid all excluded orbits. Exact one per root side via positive clause and sequential counter; complementary pairs imply their sum. OR indicators read partner letters. J1 is an occurrence clause and all forbidden triples for each letter. Diagonal inequality requires a witness site not having equal letters. Each five-set has exact two full-weight words via sequential counters, partner counts at most two, missing-letter indicators equivalent to absence from the four partners and forcing both full words to take that value. Exactly one missing incidence per set; exactly seven special sets per site. These are the counts just proved.

Choose a lexicographically least root partner list (mask order, then increasing site within mask) in its orbit under symmetries preserving $P$. Consequently symbols unused by the projection of $P$ appear in order of first use at each site (independent swaps are linear and fix $P$). Also the first 80 entries are no larger than after any site swap preserving every basis vector or simultaneous nonzero-letter permutation preserving $P$. Prefix-equality flags need only be forced true through actual ties; a smaller transformed letter is forbidden under a true flag. The same minimum witnesses all comparisons.

Projection indicators on seven, six, five sites are ORs of their four one-site extensions, pairwise exclusive by distance; use one fixed extension direction per parent. Translation by projected $P$ preserves indicators. Every four-tuple has exactly two extensions in **each** fifth direction (forbid three positives and three negatives). Every six-tuple has at least two present faces (any five contain one) and at most three unless occupied (every four positives imply occupancy).

**New compact all-root square encoding.** For each unordered cut choose rows on $M$, columns on $N$. For each row $a$ and $i\in M$, select exactly one nonzero letter $\delta_i(a)$, identified on projected period orbits. For every live edge $(a,b)$ require that the five-projection on $N\cup\{i\}$ contains $(b,a_i+\delta_i(a))$. This is necessary: in a square take $\delta(a)$ to be the difference to the other row, nonzero everywhere by distance; translating by a period translates both rows, leaving the difference invariant. Conversely each column has just two rows, so at an occupied edge the indicated differing letters must all come from the unique other row. Thus both columns of $a$ have the same other row. Checking one representative per full orbit suffices by translation. This imposes square closure everywhere without enumerating all potential opposite corners. Only **root** diagonal uniqueness is explicitly encoded; one must not infer phase consistency from SAT.

**Certification.** No assumptions or blocking clauses. Binary proof from the same solver, regenerate identical DIMACS, require successful native drat-trim return and `s VERIFIED`, retain gzip and SHA-256s. Other outcomes are open. For SAT reconstruct 512 words and check distance, intersections, rooted colouring and exact modular elimination of square diagonal-sum differences equal to half a turn. At multiplicity two all rectangles are forced. Moduli tried include $2^{513}$: any nonzero rank-$r$ minor of these rows has absolute value at most $2^r$ by Hadamard (row norm two), so every Smith invariant has 2-adic valuation at most 512. A consistent circle solution with half-integral right-hand sides therefore admits this dyadic denominator by Smith reduction. Only an engine score below $10^{-12}$ writes `HIT-*`; a failed phase test on one support never closes the frame.

## Verified (dry start, not exclusions)

Both supervised 60-second starts exited 0. The first, before adding redundant seven-per-site counters, reached 11,031 conflicts. Final run: all eight passed initial/quota and hit the joint cap, no closure. `2-00001` encoded 190,400 variables and 8,196,055 solver clauses. Synthetic four-clause UNSAT replay succeeded; this was **not** a frame proof. The eight bases matched `open11.jsonl` restricted to nonzero period weights at least seven.

|Frame|Live cosets|Final smoke status|Conflicts|
|---|---:|---|---:|
|2-00001|14596|open, deadline|11020|
|2-00002|14596|open, screened|0|
|2-00003|14596|open, screened|0|
|2-00005|14596|open, screened|0|
|2-00011|14596|open, screened|0|
|1-00001|30980|open, screened|0|
|1-00002|30980|open, screened|0|
|0-00001|63748|open, screened|0|

**Numerical.** Normalized incumbent rescored `0.4641016151377568` with `Problem(8,4).metrics(state)["max_err"]`. No candidate found in the dry start.

**Operation and reproduction** from `research\ame84` (PowerShell). The fixed launcher gets `faulthandler.enable` in-process. The supervisor retries Python errors without children; a fatal native abort needs external relaunch. One solver at a time, 10,000,000 conflict budget each, separate equal shares of remaining wall time so all can start; limits checked between solver calls, not guarantees of that many conflicts. A run of at most 60 seconds tests the first SAT frame only. If all frames finish early, budget-limited ones can retry at double budget. Newest per-frame entries in `status.json` and `ledger.jsonl` supersede this dry table; `progress.jsonl` has intermediate conflict counts in case of interruption. CNF, DRAT and local DLL ignored; rebuild DLL on fresh checkout.

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\eac9d50a-ca2e-46cc-8cc7-a0aea05ea898\k2-eight'
Push-Location $d; .\build.ps1; Pop-Location
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 60
Get-Content "$d\progress.jsonl" -Tail 30
@'
import sys,os,json
sys.path.insert(0,sys.argv[1]);import close_frames as c
ref=next(c.OUT.parents[2].glob('notes\\aletheia\\589640b1-*'))
assert c.FRAMES==dict((k,b) for k,b in map(json.loads,(ref/'open11.jsonl').read_text().splitlines()) if all(c.WT[x]>=7 for x in c.s.span(b)[1:]))
clauses=[[1,2],[1,-2],[-1,2],[-1,-2]]
c.CNF.write_text('p cnf 2 4\n1 2 0\n1 -2 0\n-1 2 0\n-1 -2 0\n')
with c.s.Cadical195(with_proof=True) as sat:
 sat.append_formula(clauses); assert sat.solve() is False;c.pysolvers.flushpr(sat.prfp);sat.prfile.seek(0);c.TRACE.write_bytes(sat.prfile.read())
assert c.DLL.check(*map(os.fsencode,(c.CNF,c.TRACE,c.LOG)))==0 and b's VERIFIED' in c.LOG.read_bytes().splitlines()
c.CNF.unlink();c.TRACE.unlink();c.LOG.unlink()
'@ | & $py -B -X faulthandler - $d
& $py -B -X faulthandler "$d\run_supervised.py" --seconds 10730
Get-Content "$d\status.json"
# For any subsequently closed key:
# & $py -B -X faulthandler "$d\run_supervised.py" --recheck $key
```

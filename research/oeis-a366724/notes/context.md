# oeis-a366724: context for research agents

All paths are relative to the worktree root
`C:\Users\hazelmak\.copilot\repos\copilot-worktrees\open-math-agents\hazelmak-silver-guide`.
Research directory: `research\oeis-a366724`.

## 1. The problem and why the main theorem is out of reach

OEIS A366724(n) is the first index where A366574 equals n. A366574 is defined by a(1) = 1, and a(n) is the length
of the longest arithmetic progression of indices in 1..n-1 on which the sequence equals a(n-1). The board target
(`statements/oeis-a366724.lean`, `OMA.S_oeis_a366724.main`) is `24 * firstIdx n = (n-1)(n^3+3n^2-10n+72)` for n > 1.

The sequence is (numerically, through millions of terms) `1, 1` followed by phases k = 2, 3, ...: phase k reads
`k`, then for j = 1..k-1 the block `j, j+1, ..., k` repeated j times, then `k, k`.

The accepted upstream reduction `reductions/oeis-a366724.R1.lean` (copy: `lean\R1_upstream.lean`) proves
`H1 → H2 → H3 → main`:
- **H1**: no 3-term AP among positions of the value 1, i.e. `F(a) + F(c) ≠ 2 F(b)` for the quartic
  `24 F(n) = n^4 + 2n^3 - 13n^2 + 82n - 72` (plus the seed position). This is an integral-point problem on a quartic
  (K3-type) surface with no congruence obstruction (`a = b = c` is a local solution everywhere) and with near misses.
  No 3-AP exists with middle index up to 10^6 (earlier agents; we re-checked to 10^5). Many earlier agents released
  the problem as too hard for this reason. **H1 is necessary for the conjecture** (a 3-AP among 1-positions would make
  some later term after a 1 equal 3), so the main theorem cannot be proved without it.
- **H2**: for v ≥ 2, no (v+2)-term AP among positions of v across phases: also Diophantine.
- **H3**: a purely combinatorial single-phase lemma, no number theory. **This is our current target.** It is an
  open board step worth 9 points: `oeis-a366724.R1.H3`, proof file `proofs/oeis-a366724.R1.H3.lean`.

## 2. H3 exactly (Lean, verbatim from upstream)

```lean
def H3 : Prop :=
  ∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
    t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) + (j - 1) * (k + 1 - j) →
    ¬ ∀ i ≤ j, i * m ≤ t ∧ (t - i * m = 0 ∨
      (∃ j' r : ℕ, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
        t - i * m = (∑ s ∈ Finset.range j', s * (k + 1 - s)) + (r + 1) * (k + 1 - j')) ∨
      t - i * m = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)
```

Submission skeleton (`proofs/oeis-a366724.R1.H3.lean`):

```lean
import OMAReductions.R_oeis_a366724_R1

theorem OMA.solution : OMA.R_oeis_a366724_R1.H3 := by
  sorry
```

Rules: no `sorry`, no `admit`, no new `axiom`, no `native_decide`, **no double-quote character anywhere in the file**
(write comments without it). Only `propext`, `Classical.choice`, `Quot.sound` axioms. Helper lemmas are allowed in
the same file (put them in a private namespace). Lean 4 v4.33.1 with Mathlib (formal-conjectures pin 9097e2f9).

## 3. Plain-language reading of H3

Write S(k, r) = Σ_{s<r} s(k+1-s) and G_r = k+1-r. The point set
Q_k = {0} ∪ {S(k,r) + s·G_r : 1 ≤ r ≤ k-1, 1 ≤ s ≤ r} ∪ {S(k,k) + 1}
consists of the offsets of the value k inside phase k. Its consecutive gaps are
`k` (once), `k-1` (twice), `k-2` (three times), ..., `2` (k-1 times), then `1` (once): "row r" has r gaps of size
G_r = k+1-r for r = 1..k-1, and a final row k with a single gap 1. Note S(k, r+1) = S(k, r) + r·G_r, so the point
S(k,r) + r·G_r ends row r and starts row r+1.

Index the points by m = 0, 1, 2, ... in increasing order; the point after m gaps is at position
p(m) = K·m − Φ(m), where K = k+1, ρ(m) is the row of the m-th gap (ρ(m) = r iff r(r-1)/2 < m ≤ r(r+1)/2) and
Φ(m) = Σ_{m' ≤ m} ρ(m'). Point (r, s) (s ≥ 1 gaps into row r) has index r(r-1)/2 + s.

H3 for (k, j) says: the points with index ≤ M_j := j(j-1)/2 + (j-1) (all of rows 1..j-1 and the first j-1 gaps of
row j; for j = k this is all of Q_k) contain no arithmetic progression of j+1 terms (j steps). Note `i ≤ j` in
H3 gives j+1 terms t, t-m, ..., t-jm with common difference m ≥ 1. The bound is sharp: row j-1 alone gives j terms.

## 4. Verified observations (coordinator, numerically or by short arguments)

1. **Refined invariant (numerically true for all k ≤ 60, every AP):** if an AP with L steps ends at point (R, s)
   (1 ≤ s ≤ R, and s = 1 if R = k), then L ≤ max(R − 1, s). This implies H3 (prefix ⇒ R ≤ j−1, or R = j and s ≤ j−1).
   Checker: `python tools\h3_invariant_check.py 60` (prints `violations 0`).
2. **Concavity:** gaps are nonincreasing, so if n_i is the number of gaps spanned by the i-th step of an AP, then
   n_1 ≤ n_2 ≤ ... ≤ n_L.
3. **Counting:** strictly increasing counts give Σ n_i ≥ L(L+1)/2. With L = j, j(j+1)/2 > M_j, so some n_i = n_{i+1}.
4. **Equal counts force a constant row:** if n_i = n_{i+1} = n, the two windows have the same sum with gaps
   elementwise ≥, so all 2n gaps are equal: both steps lie inside one row r, d = n·G_r, and 2n ≤ (gaps of row r
   available in the prefix).
5. **Divisibility:** gcd(G, G−1) = 1, so two adjacent rows both hosting two AP points need G_r·(G_r − 1) | d.
6. **Blocking rows:** an AP cannot jump over a row of length > d, and a row containing two consecutive AP points has
   G_r | d. Multi-row APs found numerically are rare and short (max about 5k/6 steps, living in the last rows with
   G = 3, 2 and d = 6).
7. An earlier agent (wiki failure report) sketched a proof of this within-phase statement: counts per step are
   nondecreasing; if equal counts occur twice in a row of gap D with D(D−1) > d the progression cannot leave that
   row; otherwise cut at the largest s with s(s−1) ≤ d; the high-gap part uses distinct counts and the low-gap part
   has bounded total span; combined bound < J for s ≥ 90, and exact integer checks handle 76 residual triples for
   smaller s. This is not verified and its finite checks are awkward in Lean (no native_decide). Prefer a uniform
   argument.

## 5. Tools

- `python tools\check.py <file.lean>`: compiles a submission-form file against the local Lean daemon
  (127.0.0.1:8741, Mathlib preloaded; replaces the OMAReductions import by `lean\stub_R1.lean`). Prints
  `RESULT: OK` only if it compiles with no sorry and no forbidden tokens. Each check takes seconds once the daemon
  is warm; if the daemon is down it falls back to a slow cold compile.
- `python tools\h3_invariant_check.py <K>`: brute-force check of the refined invariant for k ≤ K.
- `python tools\seq.py <N>`: first N terms of A366574.
- Lint for submission: `python tools\lint.py <file>` from the worktree root.

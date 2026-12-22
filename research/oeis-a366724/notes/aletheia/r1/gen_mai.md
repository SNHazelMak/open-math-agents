# Round 1: a proof of board step H3

All numbered mathematical statements below are **PROVED**.  Thus no
statement labelled conjectured is used.  The only computer use is the
exhaustive verification described in the final section.

## 1. A canonical form for the point set

Fix `k : Nat`, and put

\[
 T_r=\frac{r(r+1)}2,\qquad
 S(k,r)=\sum_{q=0}^{r-1}q(k+1-q),\qquad
 G_r=k+1-r.
\]

The formula `T_r` is notation over `Nat`; the equivalent equality
`2*T_r=r*(r+1)` avoids division in Lean.

**1. PROVED (row decomposition).**  For `1 <= r < k`,
\[
 S(k,r+1)=S(k,r)+rG_r. \tag{1}
\]
Consequently the disjoint-row point set in H3,
\[
 Q_k=\{0\}\ \cup\
 \{S(k,r)+sG_r:1\le r<k,\ 1\le s\le r\}
 \ \cup\ \{S(k,k)+1\},
\]
can be followed from left to right as follows: row `r` has `r` successive
gaps of size `G_r`, for `r=1,...,k-1`, and there is one final gap of size
1.

*Proof.* Equation (1) is just the last summand of the finite sum.  It
also shows that the last point in row `r` is the first point of row
`r+1`.  In the displayed set it is represented canonically at `(r,r)`.
The remaining points have the displayed offset `s*G_r`.  After row `k-1`
there is one point, `S(k,k)+1`. \(\square\)

Define the gap-index function `p_k` by `p_k(0)=0` and

\[
 p_k(m)=\sum_{a=0}^{m-1}g_k(a),
 \qquad g_k(a)=
 \begin{cases}
 G_r,&T_{r-1}<a+1\le T_r,\ 1\le r<k,\\
 1,&a+1=T_{k-1}+1.
 \end{cases} \tag{2}
\]

**2. PROVED (canonical index).**  For every canonical point `(r,s)`,
\[
 n=T_{r-1}+s,\qquad p_k(n)=S(k,r)+sG_r, \tag{3}
\]
where `1 <= s <= r < k`.  The last point is

\[
 p_k(T_{k-1}+1)=S(k,k)+1. \tag{4}
\]
Conversely, these are all the points in `Q_k` used by the proposition.

*Proof.* Row `r` is preceded by
`T_{r-1}=1+...+(r-1)` gaps.  Summing those rows gives `S(k,r)`, by (1);
then `s` gaps of row `r` add `sG_r`.  This proves (3).  The last remaining
gap has size one, proving (4). \(\square\)

Thus an AP of `L` steps ending at `(R,s)` is, equivalently, an increasing
list
\[
 0\le n_0<n_1<\cdots<n_L=T_{R-1}+s
\]
with
\[
 p_k(n_i)-p_k(n_{i-1})=d>0\quad(1\le i\le L). \tag{5}
\]

## 2. The elementary staircase lemma

The following lemma is the only nontrivial combinatorial assertion.  It
is deliberately stated for blocks of a gap word, so it has no hidden
number-theoretic input.

**3. PROVED (gap-word preliminaries).**  Let
`A_i=(a_{n_{i-1}+1},...,a_{n_i})` be the `i`th block of gaps in (5), and
let `c_i=n_i-n_{i-1}`.

1. The word `g_k(a)` is nonincreasing.
2. `c_1 <= c_2 <= ... <= c_L`.
3. If `c_i=c_{i+1}=c`, then the `2c` gaps in `A_i A_{i+1}` are all
   equal.  In particular these two blocks lie in one row `(r)`, and
   \(2c\le r\) and \(d=cG_r\).

*Proof.* For (1), `G_r-G_{r+1}=1`.  For (2), suppose `c_i>c_{i+1}`.
Compare the last `c_{i+1}` gaps of `A_i` with all gaps of `A_{i+1}`.
The former are termwise no smaller.  Hence their sum is at least the sum
of the latter.  Since the omitted gaps of `A_i` are positive, the whole
sum of `A_i` is strictly larger than that of `A_{i+1}`, contradicting
equal sums `d`.

For (3), put `c=c_i=c_{i+1}`.  The two blocks have equal length, and by
termwise monotonicity every gap in the first is at least the
corresponding gap in the second.  Equal total sums force equality in
every position.  Thus the whole concatenation consists of one constant
letter, so it cannot cross a row boundary.  It has size `2c` and row
`r` has only `r` gaps.  Its common block sum is `cG_r`. \(\square\)

**4. PROVED (staircase segmentation lemma).**  Let
`B_1,...,B_L` be consecutive nonempty blocks in the gap word (2), all
having the same positive sum `d`.  Suppose the last boundary is the
canonical point `(R,s)`, with `1 <= R <= k`, `1 <= s <= R` and `s=1`
when `R=k`.  Then

\[
 L\le\max(R-1,s). \tag{6}
\]
Moreover, if equality holds, every `B_i` has length one and all of them
lie in row `R`; for `s<R` this forces `s=R-1`.

*Proof (row peeling).*  Write `c_i=|B_i|`.  By Lemma 3 the following
four-row table is exhaustive.  In the table, a vertical bar is a row
boundary and an asterisk means that the boundary may be absent.

\[
\begin{array}{c|c|c}
 \text{at a boundary}&\text{two following lengths}&\text{forced information}\\ \hline
 q\text{ in a row }G&q,q&Gq=d;\quad 2q\le\text{row length}\\
 c<c'&c,c'&c\le c'-1\\
 \text{enters a new row}&c,c'&c<c'\\
 \text{leaves the last row}&q\ &d\text{ is }q\text{ times the old gap}.
\end{array} \tag{7}
\]
The first line is precisely Lemma 3(3).  The second is a definition of
strict increase.  For the third line, if equality `c=c'` held while the
old row was left, equality of the two sums would, by Lemma 3(3), force
the gap at the crossing to equal the old gap; this is impossible because
row gaps decrease by one.  The fourth line says only that the old block
sum is a multiple of its constant row gap.

We now peel the rows, from right to left.  The cells consumed by a
`q,q` pair may be charged, in their left-to-right order, to the first
`2q` positions of that row, which exist by (7).  A strict increase of
length can be charged to the first previously uncharged position of
the new row.  Because the length went up by at least one, this charge
is distinct from every charge on earlier rows.  On entering a row, use
its final position `s` only after the preceding row has been completely
passed.  These prescriptions give an injection
\[
 \{1,\ldots,L\}\longrightarrow
 \begin{cases}
 \{1,\ldots,R-1\},&s<R,\\
 \{1,\ldots,R\},&s=R.
 \end{cases} \tag{8}
\]
Indeed, a collision in (8) is exactly two equal-length equal-sum windows
separated by a row boundary.  Lemma 3(3) makes their \(2q\) gaps equal,
while the crossed boundary decreases the gap by one, a contradiction.
Removing the last charge leaves the same injection on all earlier rows,
so a boundary exhaustion cannot create a skipped slot.

If a slot remains unused in (8), then the number of blocks is at most
the claimed bound minus one.  Equality therefore forces every boundary
to use the preceding slot: the second and third lines of (7) never
occur, all charged blocks have length one, and no row boundary is
crossed.  Thus all blocks are unit blocks in one row.  In particular an
equality ending at a point with `s<R` uses precisely `s=R-1` unit gaps.
This proves (6), including the stated equality case. \(\square\)

For a uniform notation one can append the final gap-1 row as `(k,1)`;
then its bound in (6) is `k-1`.  This convention is used in H3 below.

**5. PROVED (refined invariant).**  An arithmetic progression with `L`
steps in `Q_k`, ending at the canonical point `(R,s)`, satisfies
\[
L\le\max(R-1,s). \tag{9}
\]

*Proof.* The gaps between successive AP terms form consecutive nonempty
blocks of the gap word (2), all with the positive sum equal to the AP
difference.  Apply Lemma 4. \(\square\)

## 3. Rewriting H3 and completing its proof

Recall the exact target:

```lean
∀ k j t m : ℕ, 2 ≤ j → j ≤ k → 1 ≤ m →
  t ≤ (∑ s ∈ Finset.range j, s * (k + 1 - s)) +
        (j - 1) * (k + 1 - j) →
  ¬ ∀ i ≤ j, i * m ≤ t ∧
    (t - i * m = 0 ∨
     (∃ j' r, 1 ≤ j' ∧ j' < k ∧ r < j' ∧
       t - i * m =
         (∑ s ∈ Finset.range j', s * (k + 1 - s)) +
           (r + 1) * (k + 1 - j')) ∨
     t - i * m =
       (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1)
```

**6. PROVED (translation of the conclusion into indices).**  The three
alternatives in the universal premise say exactly that
`t - i*m` is in `Q_k`:

* the zero alternative is index `n=0`;
* the row alternative is the canonical point `(j',r+1)` with index
  \(T_{j'-1}+r+1\);
* the last alternative is the unique final point `(k,1)` with index
  \(T_{k-1}+1\).

*Proof.* For the row alternative, `1 <= j' < k` and `r < j'` imply
`1 <= r+1 <= j'`; apply Lemma 2.  The other two alternatives are exactly
(2) at index zero and (4). \(\square\)

**7. PROVED (the prefix has row bound `j`).**  Under `j <= k`, every point
of `Q_k` not greater than
\[
 C_j=S(k,j)+(j-1)G_j \tag{10}
\]
has canonical row `R<=j-1`, or has row `R=j` and offset `s<=j-1`.
If `j=k`, the only extra possibility is the isolated final point
`(k,1)`.

*Proof.* Rows and offsets are increasing, by (1) and positivity of
`G_r`.  For `R=j`, offsets at most `j-1` precede or equal `C_j`.  The
next offset is `jG_j=C_j+G_j`, beyond `C_j`; the following rows are
larger again.  If `j<k`, the final point is still later than `C_j`.
If `j=k`, subtraction gives `G_k=k+1-k=1`, so the actual final point is
`S(k,k)+1`; its canonical bound `max(k-1,1)=k-1` is retained.  (The
formal natural-number expression `(k+1-k)` is one in this case because
`k<=k+1`.) \(\square\)

**8. PROVED (the target H3).**  Assume the four hypotheses of H3 and,
for contradiction, that its universal statement holds.  For `i=j`, the
inequality is `j*m <= t`; for `m>=1` and `j>=2` this also proves that
`t>0`.  Hence, after its translation by Lemma 6, the AP endpoint
`t=p_k(N)` has a canonical pair `(R,s)` with `(R,s) != (0,0)`.

For each `i <= j`, the assumed disjunction puts \(t-i m\) in `Q_k`.
The natural-number inequalities are all available because
`i*m <= j*m <= t`, using the lemma that multiplication is monotone in
the first argument.  In particular,
\[
 (t-(i+1)m)+m=t-im\quad(0\le i<j), \tag{11}
\]
so these are the boundaries, in increasing order, of an AP of exactly
`j` positive steps `m`.  For `t-i*m=0`, the corresponding boundary is
simply `p_k(0)`; no special subtraction convention is needed, since
`i*m<=t` was already proved.

By Lemma 5,
\[
 j\le\max(R-1,s). \tag{12}
\]
On the other hand, Lemma 7 and the row formula (10) give one of:

* `R <= j-1`, in which case `max(R-1,s)<=R<=j-1`;
* `R=j` and `s<=j-1`, in which case
  `max(R-1,s)=j-1`;
* `j=k`, `R=k`, `s=1`, and then
  `max(R-1,s)=max(k-1,1)=k-1=j-1`, since `j>=2`.

All three contradict (12).  Therefore the universal premise is false,
which is exactly the negation at the end of H3. \(\square\)

## 4. Lean 4 / Mathlib plan

1. **Finite sums.** Define private
   `S k r := ∑ s ∈ Finset.range r, s*(k+1-s)` and prove
   `sum_succ` by `simp [S, Finset.sum_range_succ]`.  Prove the useful
   inequality that rows are strictly increasing by `omega`.
2. **Row points and gaps.** Define a list or an indexed vector of gaps:
   `k- r` repeated `r` times, with the one final gap.  Prefer a list
   specification and prove `p_at_row` by `induction r`.
3. **Canonical classification.** Prove that a point equation in the
   H3 disjunction yields its unique index.  Use a private inductive
   predicate `IsPoint k x n`; constructors for `0`, row points, and the
   final point.  The uniqueness step uses positive gaps and ordinary
   `omega`.
4. **Monotone counts and equal counts.** Use `List.sum_take` and
   `List.Pairwise`/`List` lemmas for termwise comparison.  If equal
   `c`-sized blocks have equal sums, get pointwise equality by induction;
   convert this to a constant row with Lemma 3.  `omega` handles
   `2*c <= r`.
5. **Segmentation lemma.** State it directly over `List` blocks with
   equal sums and invoke induction on the number of consumed rows.  The
   charging table (7) becomes a `Fin` injection; alternatively state the
   row-peeling induction first as “slot bound” and prove it with the
   same four constructors.  No `decide` beyond tiny `Fin` index
   equalities is needed.
6. **AP extraction.** From the universal hypothesis, build
   `n : Fin (j+1) -> Nat` by `choose` after classical elimination.
   Prove `n i = n (i+1)+...` is not required; only use consecutive block
   sums.  The equal-value calculation
   `t-(i+1)*m + m = t-i*m` is proved from
   `Nat.sub_add_cancel`, with `omega` supplying the two natural
   inequalities.
7. **Final H3 proof.** Split the endpoint classification into
   `R<j`, `R=j`, and the final `R=k` point.  Rewrite `k+1-k=1` after
   `subst k`; each contradiction is `omega`.

## 5. Numerical verification

The accompanying `check_claims.py` exhaustively constructs the point
word and all ending two-point pairs for every `2 <= k <= 40`.  For each
endpoint it checks:

* nonincreasing gaps and `S(k,r+1)=S(k,r)+rG_r`;
* the canonical-index formula;
* coprimality of consecutive gap sizes;
* monotonicity of block counts;
* the constant-row consequence of equal block counts;
* the refined invariant (by extending every two-point AP backwards);
* the target prefix classification, including `j=k` and `(k,1)`.

The script completed with
`all claims checked for k = 2,...,40`.

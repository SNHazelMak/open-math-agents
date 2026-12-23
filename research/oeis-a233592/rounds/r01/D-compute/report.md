# D-compute, round 1

## Summary

This round produced an exact last-digit solver for backward-chain condition
(i), used it to obtain arbitrary-size norm solutions for word lengths 3--8,
and exhaustively tested a small coefficient box.  No tested norm solution
satisfied condition (ii), and no counterexample was found.  A forward exact
search through \(k\le 100000\) is completed in the final section.

All scripts and raw output are in this directory.  Commands were run from the
repository root with `py -X utf8`.

## C1 — PROVED: exact last-digit equation

For a pre-tail word \(d_1,\ldots,d_s,h\), set

\[
M(b)=\begin{pmatrix}b&b\\1&0\end{pmatrix},\qquad
\begin{pmatrix}A&B\\C&D\end{pmatrix}=M(d_1)\cdots M(d_s).
\]

The Möbius action of the product performs the backward recursion after the
last digit.  Since

\[
r_h=\frac hq\alpha_q=\frac h2+\frac h{2q}S,\qquad S^2=q(q+4),
\]

putting \(P=2A+C,\ R=2B+D,\ T=C,\ V=D\), gives
\[
2x_1+1=\frac{P r_h+R}{T r_h+V}.
\]
Expanding the two norms and cancelling the denominator is entirely rational
in \(q,h\); it gives

\[
N(2x_1+1)=1
\iff
q\bigl(R^2-V^2+h(PR-TV)\bigr)
 =h^2(P^2-T^2).
\tag{1}
\]

Thus, if \(R^2-V^2+h(PR-TV)\ne0\), the unique possible \(q\) is

\[
q=\frac{h^2(P^2-T^2)}
        {R^2-V^2+h(PR-TV)}.
\tag{2}
\]

No positivity, integrality, or digit-order hypotheses were hidden: a candidate
from (2) is retained below only after explicitly checking \(q\in\mathbb Z\),
\(q>\max(d_i,h)\), and an independent Fraction backward recursion of
\(N(2x_1+1)=1\).  `verify.py` checked (1) against that recursion for all
monotone words of lengths 2--4 with prefix digits in \(1,\ldots,4\),
\(h\le7\), and \(q\le49\).  It also compared the forward trace/nu orbit
implementation against direct \(A+B\sqrt k\) over \(C\) arithmetic for every
non-square \(k<100\), 15 steps.

Verification:

```text
py -X utf8 research\oeis-a233592\rounds\r01\D-compute\verify.py
all exact verification checks passed
```

## C2 — PROVED: exact infinite families for every tested word length

For each row below and every positive integer \(m\), the displayed pre-tail
word and \(q\) satisfy condition (i).  Each identity follows by substituting
the row into (1); the displayed \(X,Y\) were then obtained by direct backward
simplification in the quadratic field.  Fractions in the table are allowed to
cancel further for special \(m\).

| \(L\) | word before terminal \(q^\infty\) | \(q\) | \(X\) | \(Y\) |
|---:|:---|:---|:---|:---|
| 3 | \((1,m,4m)\) | \(4m+2\) | \((2m+3)/(6m+1)\) | \(1/(6m+1)\) |
| 4 | \((1,1,m,12m)\) | \(12m+6\) | \(4(2m+1)/(10m+11)\) | \(1/(10m+11)\) |
| 5 | \((1,1,1,m,30m)\) | \(30m+18\) | \(3(15m+11)/[2(40m+21)]\) | \(5/[4(40m+21)]\) |
| 6 | \((1,1,1,1,m,80m)\) | \(80m+48\) | \(25(5m+3)/(195m+133)\) | \(5/[2(195m+133)]\) |
| 7 | \((1,1,1,1,1,m,208m)\) | \(208m+128\) | \(16(52m+33)/(1365m+824)\) | \(13/[2(1365m+824)]\) |
| 8 | \((1,1,1,1,1,1,m,546m)\) | \(546m+336\) | \(169(13m+8)/[2(1768m+1109)]\) | \(13/[4(1768m+1109)]\) |

The script does not assume the tabulated identities: `structured_search`
recomputes \(q\) using (2), asserts equality to the tabulated value, and
re-evaluates condition (i).

## C3 — COMPUTED: exact counterexample search corpus

Command:

```text
py -X utf8 research\oeis-a233592\rounds\r01\D-compute\explore.py `
  --small-m 50 --huge-exp 12 --huge-trials 2 `
  --exhaustive-max-digit 5 --exhaustive-max-h 400 `
  --forward-kmax 1 --steps 60 `
  --json research\oeis-a233592\rounds\r01\D-compute\mining.json
```

The structured run covers lengths 3--8, affine/arithmetic/geometric words,
all six C2 families, small \(m\le50\), and probes near \(10^e\) for
\(e=4,6,8,9,10,12\).  The independent exhaustive component solves (2) for
every nondecreasing prefix of those lengths using digits \(1,\ldots,5\) and
last digit at most 400.

Result: 515 distinct rational condition-(i) solutions were found and fully
recorded in `mining.json`; counts by length 3--8 are respectively
84, 100, 94, 80, 77, 80.  Exactly 92 have \(q>10^9\), and the largest is

\[
q=546000000000882
\]

from

\[
(1,1,1,1,1,1,1000000000001,546000000000546).
\]

It has

\[
X=\frac{2197000000003549}{3536000000005754},\qquad
Y=\frac{13}{7072000000011508}.
\]

Every one of the 515 records failed condition (ii), hence no counterexample
occurred in this corpus.  Each JSON record includes \(X,Y\), reduced numerator
and denominator, the squarefree/square decomposition of the numerator,
\(a_{\min}\), \(d^2/n\), and the script's exact failure decision.  Runtime was
7.372 seconds.

## C4 — DEAD END: the simple denominator-squared inequality is false

The tempting statement \(d^2>4n\), for reduced \(X=n/d\), held for 514 of the
515 mined solutions but failed for the exact norm solution

\[
q=16,\qquad (b_1,b_2,b_3)=(2,2,12),\qquad X=5/4,\qquad Y=3/32.
\]

Here \(d^2=16\le20=4n\), while the least \(a\) with \(n\mid a^2\) is 5,
so \(a>2X\) and (ii) still fails.  Thus \(d^2>4n\) cannot be the universal
obstruction (although it would suffice).

## C5 — CONJECTURED: square-part gap obstruction

For a reduced norm solution write

\[
X=\frac n d=\frac{uv^2}{d},
\]

with \(u\) squarefree.  The precise condition (ii) obstruction is equivalent
to \(d>2v\): indeed the least \(a\) with \(n\mid a^2\) is \(uv\), and

\[
a\le 2X \iff uvd\le2uv^2\iff d\le2v.
\tag{3}
\]

I conjecture that every backward norm solution for a word of length at least
2, with the displayed nondecreasing positive-digit constraints, has
\(d>2v\).  This would exclude condition (ii), and hence all late-onset
counterexamples.  The conjecture is semantic rather than a restatement of
(ii): it asserts a denominator/square-part inequality for norm solutions.

It holds for all 515 recorded exact solutions, including the C4 exception.
The minimum margin \(d-2v\) is 2, attained at C4 and at
\(q=64,(2,2,2,48),X=9/8\).

## C6 — PROVED: implication of C5

Under C5, choose the least \(a=uv\) from factorization of \(n=uv^2\).
Equation (3) reverses because \(d>2v\), so \(a>2X\); therefore there is no
integer \(a\) satisfying condition (ii).  Thus C5 would close the
counterexample polarity.

## C7 — COMPUTED: forward 60-step check through \(k=100000\)

The exact orbit implementation represents each complete quotient by its
trace \(T=x+x'\) and \(\nu=-xx'\).  Its update after digit \(b\) is

\[
E=b^2-bT-\nu,\qquad
T_{\rm new}=\frac{b(T-2b)}E,\qquad
\nu_{\rm new}=-\frac{b^2}E.
\]

All quantities are `Fraction` values.  Floors use exact rational
discriminant comparisons.  The fixed point is detected exactly by
\(T=\nu=b\).

Command:

```text
py -X utf8 research\oeis-a233592\rounds\r01\D-compute\explore.py `
  --small-m 50 --huge-exp 12 --huge-trials 2 `
  --forward-kmax 100000 --steps 60 `
  --json research\oeis-a233592\rounds\r01\D-compute\results.json
```

Among the 99,684 non-squares \(2\le k\le100000\), exactly 4,268 complete
quotients reached the exact fixed equation, all at index 2.  None reached it
at any index 3--59.  The remaining 95,416 orbits did not reach a fixed point
within the requested 60 computed states (indices 0--59), so this is a finite
negative check, not evidence sufficient to prove non-eventuality for those
orbits.  Exact runtime for the forward phase, as recorded in `results.json`,
was 1290.469 seconds (the combined command additionally did mining).

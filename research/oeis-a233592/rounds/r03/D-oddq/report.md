# Round 3: D-oddq

Work started 2026-12-22. Source dossier and verified notebook read. This report separates PROVED, COMPUTED, CONJECTURED, and DEAD END claims; all computations use exact integers.

## Method

The rerunnable scanner is `candidate_scan.py`.  For
\(A x^2=B x+C\), with \(A,C>0\), it computes
\[
b=\left\lfloor\frac{B+\sqrt{B^2+4AC}}{2A}\right\rfloor
\]
and the exact update
\[
(A,B,C)\leftarrow(Bb+C-Ab^2,\ b(2Ab-B),\ Ab^2),
\]
followed by division by the common gcd.  Thus neither floating point nor a
decimal square-root approximation enters candidate generation or orbit
evaluation.  A cycle is accepted only after an exact normalized \((A,B,C)\)
state repeats.  The CSV records every candidate, its exact \(w/j\), its
exact \(b_1/q\), and \(x_1=m^2/(k-m^2)+(m/(k-m^2))\sqrt k\).

## PROVED C1 — the exact first-digit gap, and the parity bottleneck

Let the candidate be \(k=j^2u\), \(c^2u=q(q+4)\), \(m=\lfloor\sqrt k\rfloor\),
and \(w=j(q+2)-cm\).  Suppose \(w<2j\), so \(jq<cm\).  Put
\(\alpha=(q+\sqrt{q(q+4)})/2\) and \(D=\sqrt{q(q+4)}=2\alpha-q\).
The identity \(c\sqrt k=jD\) and \(jq<cm\) give
\[
q\sqrt k<mD<m(q+2).
\]
Since \(\sqrt k>m\), this is
\(q(\sqrt k-m)<2m\), hence \(x_1=m/(\sqrt k-m)>q/2\).  Therefore
\(2b_1\ge q\) when \(q\) is even.  For odd \(q=2r+1\), the rigorous
conclusion is only \(b_1\ge r\), equivalently \(2b_1\ge q-1\): the
strict real inequality \(x_1>r+1/2\) does not imply
\(\lfloor x_1\rfloor\ge r+1\).

For even \(q\), the conjugate calculation in the submitted H1 proof now
applies.  With \(y_0=\sqrt k\), \(y_{n+1}=b_n/(b_n+y_n)\), one has
\(0<y_n<1\), \(2y_1<1\), and the gap inequality gives
\(q<2\alpha y_1\).  At a hypothetical first hit
\(x_{n+1}=\alpha\), the proved conjugate-root and predecessor identities
give \(b_n=\alpha y_n\), with \(b_n<q\).  If the hit is \(x_1=\alpha\),
then \(b_0=\alpha y_0=\alpha\sqrt k>\alpha>q\), a contradiction; a hit
already at \(x_0\) is also impossible because the conjugate-root identity
would give \(y_0=x_0-q<x_0=y_0\).  For \(n=1\), the preceding
inequalities give \(q<2b_1<q+1\), impossible for an integer.  For
\(n\ge2\), monotonicity and \(2b_1\ge q\), together with \(y_{n}<1\) and
\(q-1<q(\alpha-q)\), give \(q-1<\alpha y_n=b_n\), impossible because
\(b_n\le q-1\).  This is exactly the existing `exclusion` argument; only
the proof of \(2b_1\ge q\) was previously written using `Even q`.

Consequently the existing proof excludes \(w<2j\) for even \(q\).  For
odd \(q\), the conjugate identity does give the hypothetical hit
inequality \(q<2\alpha y_1=2b_1\) at a predecessor \(n=1\), but it does
not follow from \(x_1>q/2\) by flooring.  Thus parity removal is exactly
the gap recorded in D1; no odd near-gap proof is claimed here.  All
denominators used above are positive because \(m<\sqrt k\) and \(q>0\).

## COMPUTED C2 — complete odd-\(q\) candidate audit to \(200000\)

Command (run from this report's directory):

```text
py -X utf8 candidate_scan.py --max-q 200000 --mode odd \
  --output odd-200000.csv --summary odd-200000.json
```

The run selected odd \(q\le200000\) with \(q+4\) not squarefree and wrote
all \(j=1,\ldots,c-1\), including the 30,318 regular rows with \(c\mid jq\).
There are 18,946 terminal-digit values \(q\) and 667,358 total candidates.
All decompositions satisfy \(c^2u=q(q+4)\), \(u\) squarefree, \(k=j^2u\),
and all recorded rational pairs are
\(x_1=m^2/(k-m^2)+(m/(k-m^2))\sqrt k\).

Of these, 666,926 have an exact first digit \(>q\), 432 repeat an exact
\((A,B,C)\) state before doing so, and none reached the 100,000-step
limit.  Every repeated state is a one-state cycle starting at index 2,
with digit \(r=b_2=2b_1<q\).  Thus no computed odd candidate reaches an
odd-\(q\) fixed point.

The 30,318 regular rows are structurally excluded from a hypothetical odd
tail by the already proved square-ratio branch.  Removing them leaves
637,040 nonintegral rows: 636,608 escape and 432 enter the lower \(r\)-tail.
For those nonintegral rows the computed dichotomy is exact:

* 483,849 have \(w<2j\) and \(2b_1>q\);
* 153,191 have \(w>2j\) and \(2b_1<q\);
* no nonintegral row has \(w=2j\).

Every bounded cycle has \(w>3j\); the minimum is \(w/j=5\), and the
largest cyclic terminal ratio is \(r/q=5776/15125\), attained by
\((q,c,u,j,k)=(15125,6765,5,17,1445)\) (and its integral multiples in
the same \(j\)-class that remain below \(c\)).

Among the 527,901 nonintegral rows with \(w\le3j\), the largest exact
escape index is 8.  The remaining hard rows have \(w>3j\); among them the
largest escape index is 17.  The two index-17 rows are:

1. \((q,c,u,j,k,m,w)=(55447,6319,77,1,77,8,4897)\), with
   \(w/j=4897\), \(b_1/q=10/55447\),
   \(x_1=64/13+(8/13)\sqrt{77}\), and digits
   `8,10,30,31,71,72,89,91,101,135,356,610,5542,8103,8472,22323,50663,312045`.
2. \((q,c,u,j,k,m,w)=(104325,1615,4173,1,4173,64,967)\), with
   \(w/j=967\), \(b_1/q=106/104325\),
   \(x_1=4096/77+(64/77)\sqrt{4173}\), and digits
   `64,106,119,255,619,636,853,879,894,2454,7209,9197,15607,41355,54761,55949,94920,515600`.

In both rows index 17 is the final displayed (first \(>q\)) digit.  The
full per-candidate record, including every shorter prefix, is
`odd-200000.csv`.

## COMPUTED C3 — far-gap answer for even \(q\) to \(200000\)

Command:

```text
py -X utf8 candidate_scan.py --max-q 200000 --mode even \
  --output even-200000.csv --summary even-200000.json
```

The 22,045 represented values of \(q\) give 601,601 rows satisfying the
integer hypotheses of R2.H2.R1.H2: even \(q\), \(c\ge8\), the required
2-adic divisibilities, \(c\nmid jq\), \(2j<w\le c+1\), and
\(w\nmid cm\).  All 601,601 have \(2b_1<q\).  Exactly 599,826 escape;
1,775 repeat a one-state tail at index 2; none hits the orbit limit.
Each of the 1,775 cycles has \(b_2=2b_1<q\), \(w>3j\), and minimum
\(w/j=6\).  The maximum cyclic terminal ratio is \(37632/140450\)
\(=18816/70225\).

Among far-gap rows with \(w\le3j\), the greatest escape index is 10;
among those with \(w>3j\), it is 19.  The three index-19 rows are:

1. \(q=69628,c=1664,u=1751,j=4,k=28016,m=167,w=632\):
   \(w/j=158\), \(b_1/q=439/69628\),
   \(x_1=27889/127+(167/127)\sqrt{28016}\).
2. Same \(q,c,u\), with \(j=8,k=112064,m=334,w=1264\):
   \(w/j=158\), \(b_1/q=439/69628\),
   \(x_1=27889/127+(167/254)\sqrt{112064}\).
3. \(q=110446,c=23030,u=23,j=2,k=92,m=9,w=13626\):
   \(w/j=6813\), \(b_1/q=15/110446\),
   \(x_1=81/11+(9/11)\sqrt{92}\).

Their exact full digits are in `even-200000.csv`.

From this report's directory, the exact audit command is

```text
py -X utf8 verify_scans.py
```

It independently regenerated the complete expected \((q,j,c,u,k,m,w)\)
coverage (667,358 odd and 601,601 even rows), checked the exact factors,
the rationalized \(x_1\) formula, independently floored \(x_1\) by integer
sign/square comparisons, and checked every escape prefix and cycle.

## CONJECTURED C4 — useful induction inequalities for the hard branch

The following inequalities are exactly true on all 153,191 hard odd rows
and all 601,601 even far-gap rows, but are only conjectured here as
uniform statements:

\[
 w>2j \quad\Longrightarrow\quad 2b_1<q. \tag{I1}
\]

For a hypothetical first hit \(x_{n+1}=\alpha_q\), the conjugate
identity supplies the stronger, parity-free necessary digit condition
\[
 q<2b_n<2q,\qquad d_n:=q-b_n\in\mathbb N_{>0}. \tag{I2}
\]
For \(n\ge3\), substituting
\(b_n=\alpha b_{n-1}/(b_{n-1}+y_{n-1})\), \(q<\alpha<q+1\), and
\(1/2<y_{n-1}<1\), gives the integer-friendly bounds
\[
 d_n b_{n-1}<b_n<2(d_n+1)b_{n-1}. \tag{I3}
\]
For \(n=2\), the already exact inequality \(0<y_1<1/2\) gives instead
\[
 2(d_2+\alpha-q)b_1<b_2,
\]
before replacing the real \(\alpha-q\) by \(0<\alpha-q<1\).

A plausible Lean induction therefore tracks one initial condition
\(2b_1<q\) from (I1) and propagates a backward word constraint from
(I2)–(I3).  The target conclusion would be that a bounded prefix cannot
change from \(2b_1<q\) to \(2b_n>q\) without producing the first
digit \(>q\).  The data do not prove that implication: in the late
escape examples the prefix crosses \(q/2\) several steps before escape.
The largest observed delay from the first bounded digit at least \(q/2\)
to escape was 7 (11 odd and 8 even rows).  Thus (I2)–(I3) are a sharper
certified necessary condition, not a completed proof.

## COMPUTED C5 — the proposed \(w>3j\) law

For an infinite orbit staying at or below \(q\), NB2 already proves the
necessary condition \(w>3j\).  The finite audit confirms the
strong empirical form requested here: all 2,207 bounded cycles
(432 odd, 1,775 even) have \(w>3j\).  Conversely, there are many
near/far candidates with \(w\le3j\), but every one escapes by index 8 in
the odd set and index 10 in the even far-gap set.  This is evidence for,
not a proof of, a uniform finite bound in terms of a \(w/j\le3\)
argument.

## DEAD END D1 — removing `Even q` by flooring \(x_1>q/2\)

This route fails precisely.  For odd \(q=2r+1\), \(x_1>r+1/2\) only
implies \(b_1\ge r\), not \(b_1\ge r+1\).  The submitted conjugate proof
needs \(2b_1\ge q\), which is automatic from \(x_1>q/2\) only when \(q\)
is even.  Thus the identity and its integer predecessor consequences do
not by themselves eliminate odd \(q\).  The full odd H1 remains open;
after the accepted NB2 result, its unclosed candidates are within
\(w>3j\) (and the computed odd dataset contains 109,139 such rows).


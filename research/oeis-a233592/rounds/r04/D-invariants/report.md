# Round 4: D-invariants

Work started 2026-12-22. This directory is the sole output location for this round.

## Method checkpoint

The dossier, merged reductions, and verified notebook NB1-NB12 were read. I will use primitive triples $(A,B,C)$ for positive complete quotients $x=(B+\sqrt{B^2+4AC})/(2A)$, with exact integer normalization after every step, and separate computed evidence from proved statements. The intended audit covers all nonsquare $k\le200000$ for 40 steps and the exact backward trees $\alpha_q$ for $q\le200$, depth 5.

## Checkpoint 2: exact implementation and pilot

`invariant_scan_fast.py` is the rerunnable exact scanner.  It represents each complete quotient as a primitive triple $(A,B,C)$ with
$$A x^2-Bx-C=0,\qquad x=\frac{B+\sqrt{B^2+4AC}}{2A}.$$
A step with digit $b$ uses the unreduced triple
$$(C+Bb-Ab^2,\ b(2Ab-B),\ Ab^2)$$
and divides all three entries by their gcd $e$.  Thus $D=B^2+4AC$ transforms by $D^+=D(b/e)^2$; this is checked at every step.  The multiplier order is $O_D$ and its conductor $f$ satisfies $D=f^2d_K$, with $f^+=f(b/e)$.

For $i\ge1$, $x_i>1$ and $-1<x_i'<0$, so $[C,B,-A]$ is an exact reduced indefinite representative.  The lattice $L_i=\mathbb Z+\mathbb Zx_i$ has multiplier order $O_D$ and the index-$b_i$ relation
$$(x_i-b_i)L_{i+1}=b_i\mathbb Z+\mathbb Zx_i\subset L_i$$
was tracked from this representative.  Form/order changes are therefore exact; no claim is made that a repeated reduced representative is the canonical class-cycle code (see limitations below).

For $U_0=1$, $U_{i+1}=U_i(b_i+y_i)$, $y_i=-x_i'$, the scanner keeps $A_i,C_i\in\mathbb Z$ in $U_i=A_i+C_i\sqrt k$, verifies integrality at every multiplication, and checks
$$N(U_i)=A_i^2-C_i^2k=\prod_{j<i}(b_j^2-b_j\tau_j-\nu_j).$$
It records $\gcd(A_i,C_i)$ and $v_p$ for $p\le97$ in each conductor and norm-factor ratio.  The exact factorization
$$U_n/U_n'=\prod_{i<n}\frac{b_i+y_i}{b_i-x_i}$$
follows directly from this recursion (conjugation sends $y_i$ to $-x_i$).

Pilot command (within 20 minutes):
```text
py -X utf8 invariant_scan_fast.py --kmin 2 --kmax 10000 --steps 40 --qmax 1 --depth 1 --output shard-00001-10000.json
```
Result: 9,900 nonsquares, 396,000 complete quotients, 177.931 s.  The finite audit is being sharded in ranges of 10,000 so every individual run remains below 20 minutes.  A separate backward-tree run used $q\le200$, depth 5, and excluded the $\alpha_q\to\alpha_q$ self-backedge; a pilot to $k=100$ has 0 deep exact-state overlaps between actual $x_1$ and $\rho=2$ nodes of depth at least 2.

## PROVED C1 — exact form, order, and ideal transition laws

Let a state be primitive, $\gcd(A,B,C)=1$, and let
$$P_i(X)=A_iX^2-B_iX-C_i,\qquad A_i,C_i>0,\qquad D_i=B_i^2+4A_iC_i.$$
If $b_i=\lfloor x_i\rfloor$, the unreduced coefficients of $x_{i+1}=b_i/(x_i-b_i)$ are
$$(C_i+B_ib_i-A_ib_i^2,\ b_i(2A_ib_i-B_i),\ A_ib_i^2).$$
Writing $e_i$ for their three-entry gcd gives
$$D_{i+1}=D_i\left(\frac{b_i}{e_i}\right)^2.\tag{1}$$
Consequently $D_i=f_i^2d_K$ and $f_{i+1}=f_i b_i/e_i$ exactly; the fraction is an integer by the equality with an integer order conductor.  The field is fixed, but the order need not be fixed.

For $L_i=\mathbb Z+\mathbb Zx_i$, a direct multiplication check gives
$$\operatorname{End}(L_i)=\mathbb Z[A_ix_i]=O_{D_i}:$$
if $m+nx_i$ multiplies $L_i$ to itself, then $A_i\mid nB_i$ and $A_i\mid nC_i$; primitivity gives $A_i\mid n$, and the converse is immediate.  Moreover
$$(x_i-b_i)L_{i+1}=b_i\mathbb Z+\mathbb Zx_i\subset L_i,\tag{2}$$
and the right side has index $b_i$ in $L_i$.  Thus, when the orders agree, the proper ideal class of $L_{i+1}$ is represented by this explicit index-$b_i$ subideal.

For $i\ge1$, $x_i>1$ and $-1<x_i'<0$.  Hence the primitive form $[A_i,-B_i,-C_i]$ is already a reduced indefinite representative.  The data records this representative and $(d_K,f_i)$ exactly.  A canonical GL-cycle representative is finer and is discussed in D1; equality of $D_i$ is necessary for GL or SL equivalence.

## PROVED C2 — $U_n$ norm, content, and quotient factorization

With $U_0=1$ and $U_{i+1}=U_i(b_i+y_i)$, $y_i=-x_i'$, conjugation gives the exact factorization
$$\frac{U_n}{U_n'}=\prod_{i<n}\frac{b_i+y_i}{b_i-x_i}.\tag{3}$$
If $\tau_i=B_i/A_i$ and $-\nu_i=-C_i/A_i=x_ix_i'$, then
$$N(b_i+y_i)=b_i^2-b_i\tau_i-\nu_i=-\frac{C_i+B_ib_i-A_ib_i^2}{A_i}.\tag{4}$$
Therefore the independently maintained integer coefficients $U_n=A_n+C_n\sqrt k$ satisfy
$$A_n^2-C_n^2k=\prod_{i<n}(b_i^2-b_i\tau_i-\nu_i).\tag{5}$$
The content used below is $\gcd(|A_n|,|C_n|)$.  No hypothesis on periodicity is used.  At the special state $x_1=a/(\sqrt k-a)$, $\tau_1/\nu_1=2$, hence $B_1=2C_1$.

## COMPUTED C3 — complete forward audit

Commands were the following template, with 20 disjoint ranges of 10,000 integers, from `2..10000` through `190001..200000`:
```text
py -X utf8 invariant_scan_fast.py --kmin LO --kmax HI --steps 40 \
  --qmax 1 --depth 1 --output shard-LO-HI.json
py -X utf8 aggregate.py
py -X utf8 verify_results.py
```
Every shard completed in at most 231 wall seconds.  The verifier checked contiguous coverage and `states=40*radicands`.

| quantity | exact count |
|---|---:|
| nonsquare $k\le200000$ | 199,553 |
| complete quotients checked | 7,982,120 |
| states with $B=2C$ (all and only $x_1$ states) | 199,553 |
| fixed $q$-state first hit at index 2 | 6,529 |
| fixed $q$-state first hit later than index 2, in 40 steps | 0 |
| transitions $e_i=b_i$ | 250,670 |
| transitions $e_i<b_i$ | 7,714,013 |
| transitions $e_i>b_i$ | 17,437 |

The conductors were the same, increased, and decreased respectively on 250,670, 7,714,013, and 17,437 transitions.  Among equal-conductor transitions the direct reduced triple was unchanged 248,102 times and different 2,568 times.  Thus neither the primitive reduced triple nor the order is constant or monotone.  The non-totally-positive words `x_0,x_1,...` still obeyed the established $\rho_1=2$ and $\rho_i<2$ for every $i\ge2$ in the exact sample.

The $U$ content was 1 for 459,676 states and greater than 1 for 7,522,444 states; 842,902 contents (including 1) were powers of two and 7,139,218 were not.  There were 1,240,021 distinct contents, the largest having 382 bits, and the largest $|U|$ coefficient processed had 2,628 bits.  Full content counts are in `aggregate.json`.

Among the 6,529 index-2 tails, the $x_1\to\alpha_q$ transition kept the conductor/order for 1,578 radicands and changed it for 4,951; the reduced triple changed in all 6,529 cases (`compare_x1.py`).  Therefore “the order or reduced form is different from the start” cannot itself be evidence against a late tail: such changes occur on ordinary verified index-2 tails.

## COMPUTED C4 — exact $p$-adic transition table

The conductor ratio in (1) is $b_i/e_i$ and the norm multiplier in (4) is $-e_i$ times an exact denominator.  The following counts include a prime only when its valuation changed.  Every $p\le97$ is tabulated in `tables.csv` and `aggregate.json`; the first five rows are:

| $p$ | conductor-ratio changes | upward | downward | norm-factor changes | norm-factor $\Delta v_p$ range |
|---:|---:|---:|---:|---:|---:|
| 2 | 3,632,816 | 2,340,153 | 1,292,663 | 4,956,480 | $[-38,38]$ |
| 3 | 2,398,325 | 1,713,945 | 684,380 | 3,570,258 | $[-22,24]$ |
| 5 | 1,462,299 | 1,153,110 | 303,989 | 2,383,613 | $[-14,14]$ |
| 7 | 1,055,437 | 883,890 | 171,547 | 1,809,245 | $[-12,15]$ |
| 11 | 678,619 | 602,962 | 75,657 | 1,224,591 | $[-10,10]$ |

The exact negative and positive jumps show no one-sided $p$-adic monotonicity, including at primes occurring in conductor contraction.  This is data, not a conjectural general obstruction.

## COMPUTED C5 — strict-onset backward tree and actual-$x_1$ comparison

Command:
```text
py -X utf8 compare_x1.py
py -X utf8 verify_results.py
```
The root at $\alpha_q=(q+\sqrt{q^2+4q})/2$ was expanded to depth 5 for every $1\le q\le200$, retaining only legal nondecreasing pre-tail digits.  The self-preimage $\alpha_q\mapsto\alpha_q$ was excluded, so distance $d$ means at least $d$ genuine pre-tail edges.  Exact node counts were

| depth | all nodes | $\rho=2$ nodes |
|---:|---:|---:|
| 1 | 19,900 | 100 |
| 2 | 60,902 | 0 |
| 3 | 152,839 | 146 |
| 4 | 198,295 | 46 |
| 5 | 207,272 | 26 |
| total | 639,208 | 318 |

This independently reproduces NB6/C-ecf C4 at depth 2.  There are 218 distinct deep $\rho=2$ nodes (depth 3–5).  None has the same primitive state, or even the same $(d_K,f)$ order, as any actual $x_1$ for a nonsquare $k\le200000$.

A sharper finite check was made.  For a deep primitive $\rho=2$ state $(A,2C,C)$, an actual predecessor $x_0=\sqrt k$ with digit $a$ would have
$$k=a^2\left(1+\frac AC\right),\qquad C\mid a^2,\qquad
C(2a+1)>a^2A.\tag{6}$$
Primitivity gives $\gcd(A,C)=1$, so the first condition forces $a$ to be a multiple of the exact square-minimal integer of $C$; the last inequality then gives a finite bound on its multiplier.  Exact factorization of all 218 denominators found no solution to (6), hence none of these 218 deep nodes can be an actual $x_1$ for **any** radicand, not merely $k\le200000$.  The word/state records are all in `backward-analysis.json`.

## COMPUTED C6 — assessment of the requested separator

The order/discriminant sets separate the finite deep backward sample from the finite actual-$x_1$ sample, but this is not an orbit-wide obstruction: formula (1) allows orders to change, and 4,951 verified index-2 tails do change order.  Similarly, $U_n$ content and the inspected small-prime valuations are neither constant nor one-sided.  No listed simple numerical invariant is uniformly constant; no one of the exact state/order observations listed above forbids a later (rather than index-2) tail in a general proof.

## DEAD END D1 — full canonical GL/SL class cycles on every orbit state

The first implementation, `invariant_scan.py`, repeatedly continued the ordinary continued-fraction reduction until a reduced-form cycle repeated, then canonicalized its rotations for GL versus even-step SL equivalence.  A pilot of only $k\le1000$ did not finish within four minutes; the obstruction is a later runaway form such as the $k=52$ state $(6413,7470914,7468863)$ whose primitive discriminant has a continued-fraction class cycle far longer than the 40 Blazys steps.  Canonical-cycle enumeration is therefore not a 20-minute-complete invariant for the requested 7.98 million states on this implementation.

This does **not** invalidate C1–C5: every state has an exact primitive reduced representative $[A,-B,-C]$, exact order, exact ideal relation, and exact $U$ data.  It does limit the claim: I did not certify a globally canonical integer code for all GL/SL classes.  For the backward comparison C5 this omission does not matter, because equal GL or SL classes would first require equal orders/discriminants, and the computed order sets are disjoint.

## Reproduction manifest

- `invariant_scan_fast.py`: forward exact audit and backward DFS.
- `compare_x1.py`: full $q\le200$ tree, exact order comparison, and the (6) divisor test.
- `aggregate.py`, `aggregate.json`: exact merge of 20 shard summaries.
- `tables.csv`, `make_tables.py`: compact clean tables, including all primes through 97.
- `verify_results.py`: independent consistency assertions for coverage and saved outputs.
- `shard-00001-10000.json` through `shard-190001-200000.json`: per-shard exact summaries.

No direct answer, upstream patch, hidden solution, or oracle source was used.  All numerical statements above came from exact integer/Fraction arithmetic in the named scripts.

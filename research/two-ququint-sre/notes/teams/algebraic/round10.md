# Algebraic, round 10 — degree-fourteen Macaulay screen

**Verified unconditional bound: \(L=1/13\).** The new result is an
exact symmetry reduction of the unrestricted \(N^7\) certificate
test. The coefficient screens below did not decide membership. The
computation does not decide whether a physical SIC exists.

## 1. Exact reduction

Use independent formal amplitudes \(x_p,y_p\) for \(p\in\mathbb F_5^2\),
and \(N=\sum_p x_py_p\). The substitutions \(x_p=a_p+ib_p\),
\(y_p=a_p-ib_p\) are an invertible complex linear change of variables.
Choose the 13 relative labels \(D=\mathbb F_5^2/\{\pm1\}\), including
zero. For ordered \(d,e\in D\), the integer residual is

\[
G_{de}=\sum_s x_{s+d}x_{s-d}y_{s+e}y_{s-e},\qquad
R_{de}=26G_{de}-\mathbf1_{d=e}(1+\mathbf1_{d=0})N^2 .
\]

1. Keeping the \((7,7)\) component of a putative ideal identity leaves
   precisely \((5,5)\) multipliers. Denote such a monomial by \([U,V]\),
   where \(U,V\) are five-point multisets. Linear modulation multiplies
   it by the character of \(\sum U-\sum V\), whereas each \(R_{de}\)
   is unchanged because its two pairs have the same sum. Thus averaging
   over modulation leaves only equal sums. Translation of all points
   fixes the residual (reindex the center) and \(N\); average by using
   the orbits of common translations on \((U,V)\), not by recentering
   with \(1/5\) in \(\mathbb F_5\). In particular the Weyl-only count is
   564,110,025 ordered equal-sum pairs before taking translations.
   For a nonzero translation a fixed five-multiset must be one of the
   five affine cycles, each of length five and each with sum zero.
   There are 25 fixed compatible pairs per such translation. Burnside
   therefore gives \((564110025+24\cdot25)/25=22,564,425\) orbits
   for each residual before the next projection.
2. Also project onto invariants of the phase action
   \(x_p\mapsto\omega^{q(p)}x_p,\ y_p\mapsto\omega^{-q(p)}y_p\)
   for all homogeneous quadratic forms \(q\). The identity
   \(q(s+d)+q(s-d)=2q(s)+2q(d)\) makes \(R_{de}\) an eigenvector
   of character \(2(q(d)-q(e))\); the norm correction occurs only
   on the diagonal. Hence keep just those tuples \((d,e,U,V)\)
   with \(m(U)-m(V)=(0,0,2(Q(e)-Q(d)))\), where \(m\) consists
   of the two linear and three quadratic coordinate sums and
   \(Q(p)=(p_1^2,p_1p_2,p_2^2)\). The output row monomials
   \([S,T]\) have \(m(S)=m(T)\). Both conditions are affine
   invariant with the relative labels moved by the linear
   part: the extra translation terms in the quadratic difference
   cancel since the linear sums agree.
3. A linear coordinate change \(g\in\mathrm{GL}(2,5)\) moves
   \(R_{de}\) to \(R_{gd,ge}\) and fixes \(N\). Average the
   remaining *labelled products* by summing once per tuple in
   each common affine orbit. Taking the \((7,7)\) affine-invariant
   coefficients then needs one coordinate per output orbit.
   All these projections fix \(N^7\); their columns are themselves
   genuine ideal elements over the integers. Thus the resulting
   rational linear system is equivalent to membership, not merely
   necessary. In particular a solution over \(\mathbb C\) would
   also give one over \(\mathbb Q\), by Gaussian elimination of the
   same rational system. The transpose \((d,e,U,V)\mapsto(e,d,V,U)\)
   additionally commutes with the affine action and fixes the
   target. It can be projected in exactly the same way.

## 2. Counts and coefficient construction

`analysis/team_algebraic_r10_count.py` uses Burnside, independently of
the row constructor. For an affine permutation, a fixed multiset has
constant multiplicity on every cycle. The histogram for each degree
is obtained by starting with the empty multiset and, for each cycle of
length \(l\) and moment vector \(m\), adding \(r\) copies of that cycle
with increments \(rl,rm\). For a fixed required difference \(\delta\),
the number of compatible pairs is
\(\sum_m h_j(m)h_j(m-\delta)\). For output rows sum this with
\(\delta=0\) over all affine maps and divide by 12,000. For columns
take one ordered residual representative per linear orbit. Sum
the count with the required \(\delta\) over its linear stabilizer
and all translations, then divide by the product of the stabilizer
order and 25. This works since two tuples with the same representative
residual are equivalent precisely under that affine stabilizer.

The six stabilizers have orders 480, 40, 40, 40, 40, 4 and the
respective column counts are 497, 4,895, 4,895, 5,013, 4,747, 45,840.
Thus **187,205 rows by 65,887 columns**, before counting any
linear dependencies or using transpose. For the transpose count,
a fixed point of affine \(g\) followed by exchange has \(V=gU\)
and \(g^2U=U\); the residual labels must additionally satisfy
\(gd=e,\ ge=d\). The script computes \(m(gU)\) from \(m(U)\)
by expanding each linear and quadratic form under the affine map
and uses the same cycle histogram for \(g^2\).
The resulting **transpose-averaged system has 94,518 rows
and 33,496 candidate columns**.

The *defect* of a multiset pair is its degree minus the degree of
its common multiset. With \(f_j\) fixed single multisets of degree
\(j\) and \(D_j\) fixed compatible disjoint pairs, all fixed
compatible pairs of degree \(j\) number
\(\sum_{i=0}^j D_i f_{j-i}\): uniquely strip the common multiset,
which is also fixed and contributes zero moment difference.
Consequently the same Burnside sums give exact strata:

| Defect | Output rows | Labelled columns by multiplier defect |
| ---: | ---: | ---: |
| 0 | 301 | 201 |
| 1 | 0 | 0 |
| 2 | 0 | 2,094 |
| 3 | 4,697 | 8,932 |
| 4 | 17,656 | 27,256 |
| 5 | 52,770 | 27,404 |
| 6 | 72,042 | 0 |
| 7 | 39,739 | 0 |

The row generator first strips the common multiset. A first
nonempty unmatched multiset can be moved by an affine map to
contain a point \(0\), a line frame \((0,1)\) in encoded coordinates,
or the plane frame \((0,1,5)\), according to its affine span.
Enumerating frame-containing multisets thus meets every orbit.
The second multiset is taken modulo the first's affine stabilizer,
and the common part modulo the joint stabilizer. This enumerates
one representative per output orbit. To assemble a row, split
off every distinct two-point submultiset of each side. The centers
of the two pairs must agree for a Gram contribution (their halves
are taken using \(2^{-1}\), not \(5^{-1}\)). For each such pair
add 26 to the column of the leftover multiplier and relative
labels. If the submultisets coincide, subtract the norm
correction on each diagonal label, counting a distinct two-point
monomial twice and a square once. Every term in each unweighted
orbit product is counted exactly once this way, including for
non-free orbits. The column identifier first moves the ordered
labels to their representative and then minimizes the leftover
pair under its affine stabilizer; translations are enumerated
by mapping a point of the first multiset to zero. A lexicographic
minimum must put a point of maximal multiplicity at zero, so
it suffices to try those anchors. `team_algebraic_r10_audit.py`
compares 80 sampled entries against forward sums over full
affine orbits, and separately checks a periodic five-multiset.

## 3. Screen and status

The low-defect screens build the exact integer coefficients
and eliminate modulo 1009 and 1013. The matched-only system has
301 rows and 1,302 touched columns; after singleton peeling,
the 51-row core has full row rank at both primes.
Adding all defect-three rows gave 4,998 rows, 17,432 touched
columns and 310,704 nonzeros. Singleton-column peeling eliminates
a row from the search for a left dual: its coefficient in any
dual must vanish. The resulting 320-by-1,100 slice had row rank
320 at both primes. In both cases the modular full-row-rank minor
is nonzero over the rationals, and the removed equations can be
satisfied on restoration by choosing their peeled column
variables in reverse order. Thus the two smaller slices are
exactly consistent, not just consistent at the tested primes.
Adding all defect-four rows gave 22,654 rows,
44,658 touched columns and 1,031,564 nonzeros before peeling;
its core has 2,131 rows and 4,844 touched columns. The pivot
count at each prime was 2,117, and elimination with the target
gave no separating dependency. The two small-prime runs
reconstruct one exact dependence of the augmented matrix.
The larger primes \(2^{61}-1\) and \(2^{127}-1\) give the same
pivot count and allow all 14 dependencies to be reconstructed.
Each is checked over \(\mathbb Q\) against every touched column
and against the target; they are independent because they have
distinct last nonzero indices, with coefficient one there.
Thus the core rank of both \(A\) and \([A\mid b]\) is exactly
2,117, and restoring the 20,523 singleton rows gives exact
rank 22,640 for both matrices of the defect-at-most-four
subsystem. In particular **no separating coefficient functional
can be supported on these rows alone**, even over \(\mathbb Q\).
This does not prove consistency of the full system.

The complementary sweep uses transpose averaging and the zero
right-hand sides of off-diagonal rows. If all but one variable
in an off-diagonal equation are already forced to zero, the
remaining variable is forced to zero over \(\mathbb Q\). This
test uses integer coefficients and would back-substitute and
verify a rational functional if a matched row with nonzero
target were left with no variable. All 186,904 off-diagonal
affine representatives were processed, including duplicates
under transpose. The sweep encountered all 33,496 candidate
columns, forced 2,163 variables to zero, and every matched row
still had at least two active columns. This exact preprocessing
leaves 31,333 unknowns; it does not replace a rank computation
on the residual core.

Allowing two-term equations continues the same elimination:
for a homogeneous equation \(a x+b y=0\), with \(a\ne0\),
substitute \(x=-(b/a)y\) using exact fractions into all remaining
equations. Each such substitution and the removal of its source
equation preserves the solution set under back-substitution. The
combined peeling eliminated 4,681 variables, leaving **28,815**
column variables. With these substitutions imposed but other
off-diagonal equations omitted, the 301 matched rows touched
778 columns and had full row rank at both small primes.
Thus the matched rows together with the used substitutions
are consistent over \(\mathbb Q\). The other equations are still
needed; the result is not a full-system feasibility witness.

The most promising next step is sparse elimination of the
remaining off-diagonal equations, exploiting descending defect
when choosing the elimination order. The original block structure is exact:
defect is half the \(\ell_1\) distance between the two multiplicity
vectors, and the residual term changes that vector by one of
\(\ell_1\) norm at most four. Hence an entry couples output and
multiplier defects differing by at most two (the norm term
preserves defect). Use modular pivots to guide sparse elimination,
but verify either a rational solution on every row or a
rational supported dual against every touched column.

## 4. Bound and replay

For unit states let \(q(u,v)=|c(u,v)|^2\). Summing \(q\) over
\(v\) sets the two input points equal by character orthogonality,
and summing over \(u\) then gives \(25N^2=25\). Also \(q(0,0)=1\).
Thus \(P\ge (1+24^2/624)/25=1/13\) by Cauchy–Schwarz.

For the conditional improvement, let \(B_{de}=G_{de}\) on all
25 relative coordinates, and \(J_{de}=\mathbf1_{d=-e}\).
Expanding \(q(u,v)\) and setting the two unconjugated input points
to \(s+d,s-d\) yields
\(q(u,v)=\sum_d B_{d,d+u}\omega^{v\cdot(2d+u)}\).
With \(B_*=(I+J)/26\), this transform gives \(1\) at the origin
and \(1/26\) elsewhere (for nonzero \(u\), only \(d=-u/2\)
contributes). The transform of each \(u\) slice obeys Parseval
with factor 25. Since the nonorigin differences have sum zero,
\(P-1/13=\|B-B_*\|_F^2\ge26^{-2}\sum_{d,e\in D}|R_{de}|^2\).
In fact each representative entry occurs \(w_dw_e\) times
in the full residual, where \(w_0=1\) and \(w_d=2\) otherwise:
changing either relative sign just permutes the two factors
in its pair, and the same symmetry holds for \(I+J\).
If a verified identity \(N^7=\sum A_{de}R_{de}\) were found,
each \(|A_{de}|\) on the unit sphere would be bounded by its
coefficient one-norm \(C_{de}\), since \(|x_p|,|y_p|\le1\).
Cauchy–Schwarz would add \(1/(26^2\sum C_{de}^2)\) to the lower
bound (or \(1/(26^2\sum C_{de}^2/(w_dw_e))\) by weighting).
No such identity or separating functional is claimed.

From the problem directory, run `py -m analysis.team_algebraic_r10_count`,
`py -m analysis.team_algebraic_r10_audit`,
`py -m analysis.team_algebraic_r10_screen`,
`py -m analysis.team_algebraic_r10_screen --offdiag 3 --cap 20000`,
`py -m analysis.team_algebraic_r10_screen --offdiag 3 --offdiag 4 --cap 30000`,
`py -m analysis.team_algebraic_r10_peel 7 6 5 4 3`, or the same
`peel` command with `--two-term`. Adjacent `.out` files record
the runs. To reproduce the 14 checked dependencies,
append `--prime 2305843009213693951 --prime 170141183460469231731687303715884105727`
to the last `screen` command. No floating-point SDP results are
used.

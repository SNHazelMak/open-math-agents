# Algebraic, round 9 — product-column Macaulay spans

**Verified unconditional lower bound: \(L=1/13\).** This round rules out
unconditional Macaulay identities of the specified form at total
degrees six and eight.
Nonmembership of a target in a bounded-degree span is not a solution of
the underlying SIC equations and does not prove that equality is attained.

## Setup and unconditional degree-six cutoff

Treat the amplitudes \(x_p=\psi(p)\) and \(y_p=\overline{\psi(p)}\)
as independent formal variables. This is valid for testing polynomial
identities: the substitution \(x_p=a_p+i b_p,\ y_p=a_p-i b_p\) is
an invertible complex linear change of variables; a polynomial zero
for every real \(a_p,b_p\) is the zero polynomial. Write
\(N=\sum_p x_py_p\). Let \(D\) be representatives for \(d\sim-d\) in
\(\mathbb F_5^2\), including zero. Use the ordered, integer-scaled
residuals

\[
G_{de}=\sum_s x_{s+d}x_{s-d}y_{s+e}y_{s-e},\qquad
R_{de}=26G_{de}-\mathbf1_{d=e}(1+\mathbf1_{d=0})N^2 .
\]

1. The translation \(x_p\mapsto x_{p+a}\), \(y_p\mapsto y_{p+a}\)
   reindexes the sum over \(s\). Modulation by the fifth-root character
   \(\omega^{v\cdot p}\) on \(x_p\) and its inverse on \(y_p\) leaves
   every term fixed because \((s+d)+(s-d)=(s+e)+(s-e)\). Both actions
   fix \(N\); thus they fix every residual individually.
2. Average any proposed identity \(N^3=\sum_{d,e} A_{de}R_{de}\)
   over modulation and translation, taking \(A_{de}\) of bidegree
   \((1,1)\). Modulation kills \(x_i y_j\) for \(i\ne j\) by character
   orthogonality. Translation sends \(x_i y_i\) to \(N/25\) on
   average. Each averaged multiplier is therefore a scalar times
   \(N\). This gives \(N^2\in\operatorname{span}\{R_{de}\}\) after
   cancellation of the nonzero polynomial \(N\). The converse is
   immediate by multiplying by \(N\). For a degree-six identity
   with arbitrary quadratic multipliers, its \((3,3)\) component
   suffices, so other bidegrees do not evade this test.
3. Define a linear functional on the \((2,2)\) monomial basis. Its
   value is zero if the two index multisets differ, 2 if they both
   consist of a repeated point, and 1 if they agree and consist of
   distinct points. Its value on \(N^2\) is \(25\cdot2+25\cdot24=650\).
   A monomial of \(G_{de}\) can have matching multisets only if
   \(d=\pm e\), because its pair is centered at the same \(s\).
   Thus the values on \(G_{de}\) are \(0\) off diagonal,
   \(25\) on nonzero diagonal labels, and \(50\) for \(d=e=0\).
   Substitution into \(R\) gives zero on all of them. Since
   \(650\ne0\), the quartic membership, and therefore the full
   sextic membership, is impossible even over \(\mathbb C\).

An independent exact replay directly tests the integer degree-six
functional that assigns zero to mismatched multisets, and
\(\prod_p m_p!\) to a matched multiset of multiplicities \(m_p\).
It annihilates all 105,625 unrestricted rows and is 17,550 on
\(N^3\). The averaged affine generators can also be grouped under
\(\mathrm{GL}(2,5)\): the ordered relative-pair types are both zero,
exactly either label zero, two nonzero labels equal up to sign,
parallel in ratio \(\pm2\), and independent. This adds no obstruction
beyond the explicit functional.

## Order-three implementation pilot

The pilot repeats the sextic coefficient test on the fixed-point-free
order-three permutation from Round 8 (not the earlier quartic test).
The permutation is \(F(a,b)=(-b,a-b)\). The replay checks a cyclic
linear map \(T\) commuting with \(F\), transitive on the 24 nonzero
points, with \(F=T^{8k}\), \(k=1\) or \(2\). Index the nonzero points
by their position along the \(T\)-orbit. In the eigenvalue-\(\zeta\)
mode written as \(x_{Fp}=\zeta x_p\), with \(\zeta^2+\zeta+1=0\),
each 8-step wrap contributes phase \(\zeta^{k^{-1}}\) on \(x\) and
its inverse on \(y\). The origin is zero. For the trivial mode
the phases are 1 and the origin is an independent coordinate.
The remaining nontrivial mode is obtained by conjugating coefficients.

To reduce the pilot, use diagonal phases
\(\omega^{q(p)}\), \(q(a,b)=a^2-ab+b^2\bmod 5\), with inverse phases
on \(y\). They preserve the slice since \(q(Fp)=q(p)\). On each
summand of \(G_{de}\) the modulation phase is
\(\omega^{2(q(d)-q(e))}\), from the quadratic identity
\(q(s+d)+q(s-d)=2q(s)+2q(d)\). The target term is present only
when \(d=e\), where the phase is 1. Hence the generator span
is preserved, as it is by \(T\), which permutes the original labels.
The charge-zero subspace is invariant under \(T\), since
\(q(Tp)=q(T(1,0))q(p)\) as checked in the replay. Every target
monomial is charge zero, so one can delete the other charges; each
coefficient row is also homogeneous in this charge, or zero.
The remaining linear quotient identifies a monomial with each of
its cyclic translates with the indicated phase. A conflicting
stabilizer phase kills the orbit, since \(1-\zeta^j\ne0\) for
\(j=1,2\). In every other orbit the quotient can be represented
by one canonical monomial. The averaging projector onto the
invariants has exactly the span of the translate differences as
its kernel, since \(p-\operatorname{avg}_T(p)\) is their average and
the projector annihilates each difference. The norm target is
invariant; any claimed slice identity therefore descends to
this quotient. Using \((1,\zeta)\) and including each row and
\(\zeta\) times the row computes its full field span over
\(\mathbb Q\). The trivial mode requires only rational rows.

The modular coefficient/augmented ranks at both primes 1009 and 1013
are \(115/116\) in the trivial mode (118 projected rows, 641 columns)
and \(180/181\) in the nontrivial mode (276 rows, 710 columns).
These are not used as proofs. The exact fraction-free solve produces
rational duals supported on 78 and 164 columns respectively.
For each dual the script checks its numerator against every projected
row, obtaining zero, and against the projected \(N^3\), obtaining its
nonzero denominator. Thus sextic membership fails exactly on both
eigenmodes too. It does not rule out physical fiducials on either slice.

## Unconditional degree-eight cutoff

For the degree-eight analog, Weyl-average each multiplier of
bidegree \((2,2)\) separately because the \(R_{de}\) are Weyl
invariant. Modulation keeps only matching pair sums. Since 2 is
invertible in \(\mathbb F_5\), the two multisets with matching sums
have a common center and uniquely determined relative labels modulo
sign. Translation averages their monomial to \(G_{de}/25\).
Consequently the averaged multiplier space is spanned by the
169 \(G_{de}\), with disjoint monomial supports. Replacing
\(G_{de}\) by \((R_{de}+\mathbf1_{d=e}(1+\mathbf1_{d=0})N^2)/26\)
shows that the degree-eight target can be tested using only
\(N^2R_{de}\) and the unordered \(R_{de}R_{fg}\). Conversely these
are valid generators with degree-four multipliers. After averaging
over linear substitutions in \(\mathrm{GL}(2,5)\), one needs only
6 of the former orbit sums and 109 of the latter (verify by
enumeration in `analysis/team_algebraic_r9_orbits.py`). Redundancy
among these 115 generators is allowed.

The coefficient screen on 27,200 monomial columns gave modular ranks
\(108/109\) at 1009. To lift this indication, solve over the rationals
on the modular pivot-column set. The resulting coefficient functional
is supported on just five matched monomials. With points encoded
as \(5p_1+p_2\), its integer numerator weights are

| Matching four-point multiset of both sides | Weight |
| --- | ---: |
| \(0,0,0,0\) | \(-10\) |
| \(0,0,0,1\) | \(-21\) |
| \(0,0,1,1\) | \(6\) |
| \(0,0,1,2\) | \(3\) |
| \(0,0,1,5\) | \(30\) |

On \(N^4\), the corresponding coefficients are \(1,4,6,12,12\),
so the numerator is 338. The direct check with these five fixed
weights annihilates **all 115** unweighted orbit sums; it does not
depend on the modular pivot search. A functional
supported on selected columns is defined on the entire polynomial
space by assigning zero to every unselected monomial; no bound on
the exact rank of the unselected columns is required. The coefficient
of each selected monomial in the generator is computed by summing
over all distinct ordered splits of each multiset into two unordered
pairs. Each choice is exactly one pair of monomials in the product.
In the discovery pass only, an unequal pair of residual labels
is counted twice (both orders) and an equal pair once. This common
scaling on each orbit leaves the span unchanged. The verified
functional rules out membership of \(N^4\) in the full unrestricted
degree-eight span. This is a bounded-degree cutoff, not a finite
SIC existence test.

## Next step

At total degree ten the same Weyl averaging reduces \((3,3)\)
multipliers to sums of monomials with matching triple sums followed
by common translation to center zero. The center is uniquely the
triple sum divided by 3 in \(\mathbb F_5^2\). There are
\(\binom{27}{3}/25=117\) triples with repetition and center zero:
translation bijects the sets with each of the 25 centers, and the
total is \(\binom{27}{3}\). Thus only \(117^2\) Weyl-invariant
multiplier shapes are needed. A linear substitution fixing \(a\)
relative labels and \(b\) triple shapes fixes \((ab)^2\) of
the generator–multiplier label tuples (two labels of each type).
By Burnside averaging the number of orbit sums is 5,426, as counted
in the exact replay; linear dependencies may reduce it further.
Screen these at several
primes, and verify any lift as a coefficient identity (or as a
coefficient functional for nonmembership). The round's exact
negative results make further searches at degrees six and eight
unnecessary for these particular generators and multipliers.

## Replay and bound

From `research/two-ququint-sre`, run
`py -m analysis.team_algebraic_r9_macaulay` and
`py -m analysis.team_algebraic_r9_orbits`. The adjacent `.out`
files record the runs. No floating-point solver is used.

For unit states, \(q(0)=1\) and \(\sum_z q(z)=25\) by Weyl
orthogonality. Cauchy–Schwarz gives
\(P\ge (1+24^2/624)/25=1/13\).
The notebook's variance formula weights the unscaled entries
\(R_{de}/26\) by positive factors at least one in the squared
sum. If an identity with the integer-scaled \(R_{de}\) were
verified, and the multiplier coefficient one-norms were \(C_{de}\),
then Cauchy–Schwarz at \(N=1\) would add
\(1/(26^2\sum C_{de}^2)\) to the lower bound. No such identity
is claimed in this report.

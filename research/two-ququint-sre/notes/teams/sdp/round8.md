# SDP — round 8

**Verified lower bound: `1/13`, unchanged.** This round removes the explicit
pin face exactly and sparsifies the affine equations. No primal witness or
separating dual is yet certified.

Run the `analysis.team_sdp_r8_*` modules below from `research\two-ququint-sre`
with `py -m`; output files live next to the scripts. The numerical modules use
one BLAS thread.

```powershell
py -m analysis.team_sdp_r8_face
py -m analysis.team_sdp_r8_sparse
py -m analysis.team_sdp_r8_rational
py -m analysis.team_sdp_r8_galois --assemble
py -m analysis.team_sdp_r8_resolve --candidate analysis\team_sdp_r8_candidate.npy
py -m analysis.team_sdp_r8_verify analysis\team_sdp_r8_candidate.npy
```

## Exact removal of the pin face

Use the Round 7 projected cube, with distinct charge representatives `q=0`
and `q=5` (the latter is the label `(0,0,1,0)`). Let `e(T)` denote the
projected Weyl tensor associated to the multiset `T`. For each nonzero `z`,
the pin says that

```
26 e({z,-z,q}) - e({0,0,q})
```

lies in the Gram radical: the inner product with **any** cubic column is the
difference of moments that agree by removal of the `z,-z` pair. This check
uses the moment equality itself, so it does not need positivity to conclude
that the form descends. The swap equations have already allowed descent
to projected operators, as proved in the Round 7 conference report.

Here is an upper bound on the exact dimension of this additional relation
space. In pair coordinates `s=(x+y)/2, d=(x-y)/2`, the opposite Weyls
`W_z⊗W_-z` act as identity on `s` and as `W_(u,2v)` on `d`, for `z=(u,v)`.
The first pair swap acts as `J:d↦-d`. Its even subspace has dimension 13:
one fixed position and twelve two-element orbits. The compression of a
nonidentity relative Weyl to this subspace has trace `1/2`: `Tr(W)=0`
by Weyl orthogonality, and `Tr(JW)=1` because the unique fixed input for
`JW` is `d=-u/2`, where the Weyl phase is one. The identity compresses
to trace 13. Thus the pair part of every pin is traceless on the
13-dimensional even subspace. Appending a fixed `W_q` and compressing to
the symmetric cube is a linear map from that traceless space (the cube
is in the even subspace for the first pair). The pin span has dimension
at most `13²−1=168` over `Q(ω)`.

The pin span is invariant under the shear group, since the shears fix
`q` and permute the pin labels. Its character projections therefore form
a direct sum with the same total dimension. The coordinates in the
unnormalized centered-triple orbit basis select entries of the
character projection directly, so the calculation need not divide by 125.
`team_sdp_r8_face.py` reduces these coordinates modulo 101 at a root of
order five. Every computed pivot gives a nonzero minor over `Q(ω)`.
The sum of these lower bounds is 168 at each charge, so each individual
rank is exact. Both charges have sector ranks 0, 1, 2 and 12 with
multiplicities 40, 12, 72 and 1. Further modular pivot checks extend the
independent pin rows to the whole character space by selected projected
monomials. The new PSD tests on those complements are equivalent to
the old cones on the pinned affine set. In the order printed by
`team_sdp_r8_face.out`, the 15 reduced orders are:

```
q=0:  209,128,88,120,88
q=5:  209,128,88,120,128,120,88,88,88,120
```

These are all the explicit pin relations after the swap quotient. This
does not rule out further singularities implied by their combination
with the remaining affine equations or positivity.

## Exact sparse affine system

Fix four spectator labels and let `p` be minus their sum. Write `F(u,v)`
for the moment whose other two labels are `p/2+(u,v)` and `p/2−(u,v)`.
Commutativity gives `F(u,v)=F(−u,−v)`. Let `U_(u,v)=W_(u,2v)` in the
relative pair space and put `H=(1/25)Σ_(u,v) F(u,v)U_(u,v)`.
By trace orthogonality, left multiplication by `J` has matrix
`Tr(U_a† J U_b)/25` on these coefficients. The only fixed input in the
trace is `−(u_a+u_b)/2`. Its phase is `ω^[a,b]`, by inserting that input
in the two Weyl phases. Grouping the terms for `b` and `−b` gives exactly
the real cosine kernel `K` of Round 7. It follows that `K F=F` on the
unordered pair coefficients is equivalent to `JH=H`.

Alternatively, put `u=d'−d`, `r=d'+d`. The entry `25 H[d',d]`
is `D(u,r)=Σ_v ω^(v·r) F(u,v)`. The entry with `d'` replaced by
`−d'` is `D(−r,−u)=D(r,u)`, where the last equality changes `v` to `−v`
and uses evenness. The map `(d',d)↦(u,r)` is invertible modulo five.
Consequently all swap equations are equivalently `D(u,r)=D(r,u)`.
Diagonal comparisons and opposite pairs are identities, and simultaneous
negation duplicates comparisons. Each remaining row compares two
25-term sums. Take the real part times 4 and the imaginary part times
`2/sin(2π/5)`; the resulting coefficients are exactly the
`a+b sqrt(5)` integers in `WEIGHTS`. Removal of pairs inserts only powers
of `1/26`. Scaling each equation by `26³`, dividing by the common
integer gcd, and identifying equality up to sign preserve the equations.

The Round 7 charge/column representatives already cover every swap;
the four spectators are the negated multiplier and the column triple.
Now the equations for a fixed spectator multiset depend on neither the
choice of multiplier nor the internal spectator order. We therefore
deduplicate by the exact symplectic orbit records over all 24 orders
of the four spectators. `team_sdp_r8_sparse.py` gives 1,654 distinct
spectator orbits, 122,704 distinct nonzero rows of width at most 50, and
4,431,209 nonzero entries (including the normalization column). This
replaces the 1,953,433 represented dense-row equations; the new count
is not a rank claim.

## Coefficient field and strict-feasibility reduction

Rounding every moment to a rational number **cannot** yield an exact
affine point, even at degree four. Any degree-six moment solution
restricts to degree four by inserting two identity labels; this keeps
the pins, the normalization and the lower swap equations. For rational
moments the rational and radical coefficients of `A y + sqrt(5) B y = r`
must vanish separately, since `sqrt(5)` is irrational.
`team_sdp_r8_rational.py` regenerates the accepted Round 6 pinned
equations and checks exact rational RREF. The coefficient rank is 29
and the augmented rank is 30; the last row reads `0=1`. This is not an
obstruction for real moments or moments over `Q(sqrt(5))`.

Conversely a **strictly** feasible point on the reduced cones, if one
exists, can be sought using only 9,637 rational coefficients plus the
fixed normalization. Let `S` permute the orbit labels by
`(u,v)↦(u,2v)`, using the pullback convention for its action on moments.
Pairing is multiplied by 2, so applying `S` to a solution of the real
affine equations gives a solution of the conjugate equations
(`sqrt(5)↦−sqrt(5)`). This follows directly from the swap kernel:
doubling the exponents interchanges the two nontrivial cosines.
The pins and the identity are unchanged. Squaring `S` is the
anti-symplectic relabeling `(u,v)↦(u,−v)`; it acts by entrywise
conjugation of the Weyls and hence transports the cube and pin
spaces. On uncompressed Gram matrices it is a permutation of rows
and columns and hence preserves positivity and strict positivity
on the full reduced quotient. Averaging with `S²` thus preserves
strict feasibility.

For an `S²`-invariant real affine point `y`, set
`a=(y+Sy)/2`, `b=(y−Sy)/(2 sqrt(5))`. Then `Sa=a`, `Sb=−b`, and
`a+sqrt(5)b=y`. Adding and subtracting the affine equations for `y`
and `Sy` gives the rational linear equations
`A a+5 B b=r`, `B a+A b=0`. Conversely these equations imply the
original real affine equations after combining `a+sqrt(5)b`.
On each cycle of `S`, use one coefficient for `a` and, on even cycles,
one for the alternating `b`. In `team_sdp_r8_galois.out`, the exact
cycle counts (length, multiplicity) are `(1,94),(2,909),(4,3863)`,
giving `94+2(909+3863)=9638` coefficients. The code obtains the exact
orbit permutation by scaling the alternating-form record and checks
that the representative IDs give the same mapping for all records.
Any nonempty rational affine space has rational points dense in its
real locus: use rational elimination to express pivot coordinates
affinely in free ones, then approximate the free coordinates by
rationals. Strict positivity on the finite list of reduced cones
is open, proving the claimed restricted search for strict witnesses.
For feasibility with additional unidentified singularities, this
strict-witness argument alone is not an equivalence.

With `--assemble`, `team_sdp_r8_galois.py` substitutes these coordinates
into the sparse affine system and outputs the exact rational matrix
statistics: 177,549 distinct rows, 9,638 active columns (including
normalization), row width at most 90, and 10,081,767 nonzero entries.
This trades more scalar equations for much smaller rational coefficient
dimension, with no claim of linear independence. The same run checks
that the two universal 313-coordinate swap presentations have matching
rank-144 row spaces modulo 101; the characteristic-zero equivalence
is the entry calculation above, not the modular comparison alone.

## Re-solve (numerical)

`team_sdp_r8_resolve.py` builds the 15 reduced stencils, starts from an
LSQR solve of the Round 7 affine equations, and minimizes the sum of
squared deficits below a target eigenvalue of `0.002` after scaling
each cone by its mean starting diagonal. Search directions are
approximately projected onto the affine nullspace using LSQR. The
worst scaled eigenvalue moved from `−0.0539488` to `+5.9489e−10`
after five steps. The reported maximum affine residual was `1.81e−13`
and the worst unscaled cone eigenvalues were only a few `1e−15`.
Thus positive floating-point eigenvalues are not proof of a strict
affine witness. The test does not yet distinguish a very thin
strictly feasible set from a further face or an infeasibility close
to numerical precision.

`team_sdp_r8_resolve_saved.out` records the run that saves
`analysis/team_sdp_r8_candidate.npy`. The independent verifier
`py -m analysis.team_sdp_r8_verify analysis\team_sdp_r8_candidate.npy`
averages the floating seed with its `S²` image, computes its `a,b`
coordinates, then rounds the independent coordinates to dyadic
rationals of denominator `2⁶⁰`. This rounding is not a projection
onto the remaining affine equations. The affine test sums the
rational and radical numerators as integers, separately.

The PSD part does not trust the floating Cholesky. With `M` the
exact cone, it first encloses its real and imaginary entries using
the exact sums of powers of `ω`. The real parts are `1`, the values
`(±sqrt(5)−1)/4`, and repeats; the positive sine values are
`sqrt((5±sqrt(5))/8)`. Integer square roots and outward rounding
give closed dyadic root intervals, and multiplication by an outward
interval for `sqrt(5)` encloses the radical coefficients. Writing
`M=M₀+E`, the code constructs a dyadic Hermitian center `M₀` for
which the real and imaginary parts of each entry of `E` are bounded
by `2/2⁷⁵`. From the numerical Cholesky it proposes a dyadic `B`
approximating the inverse conjugate transpose of its lower factor.
The signed real and imaginary parts of `B†M₀B−I` are then computed
using only integer matrix products. The row norm of the added
`B†EB` is bounded above by `4/2⁷⁵` times the largest column
1-norm of `B` times the sum of those column norms; for complex
entries one can take `|real|+|imag|` as an upper bound on magnitude.
A total row norm strictly below `1/2` proves `B†MB>I/2` by
Hermiticity and Gershgorin. In particular `B` is invertible
and `M>I/(2||B||_F²)`. Neither a congruence check alone nor an
approximate affine residual suffices for a primal certificate.

`team_sdp_r8_verify.out` certifies positive margins for **all 15**
reduced matrices of this particular rounded vector. It also rejects
the vector as an SDP witness: **122,163 of 122,704 exact affine rows
fail**, including a normalized row with residual
`(−679808 + 154608 sqrt(5))/2⁶⁰`. The maximum absolute residual in
these integer-normalized rows is bounded above by `1772833944/2⁶⁰`.
These normalized rows are scaled differently from the numerical LSQR
residuals. The run took 241.343 seconds. Thus positive reduced matrices
are available, but no exact affine projection preserving them was
obtained. The result is neither a feasible pseudomoment nor a dual
separation, and degree six is not yet a dead end.

## Bound and next step

Weyl orthogonality applied to `|ψ⟩⟨ψ|` gives `Σ_z |c_z|²=25`.
Since `c_0=1`, Cauchy–Schwarz gives `Σ_(z≠0)|c_z|⁴≥24²/624=12/13`;
including the identity and dividing by 25 gives `1/13`.

The next step is a sparse exact affine projection in the Galois
coordinates, not more precision on a purely rational rounding.
Choose pivot columns/rows over finite fields, then use rational
reconstruction or a sparse exact solve for the pivot coordinates with
rounded free coefficients. Check **all** sparse affine rows exactly,
and verify the reduced PSD margins with integer outward bounds.

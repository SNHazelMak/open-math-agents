# Team SDP — round 7

**Rigorous lower bound: 1/13, unchanged.** The full pinned degree-six
characteristic Gram test reduces exactly to a finite SDP with 15 Hermitian
cones of orders at most 221. I did not certify infeasibility or produce an
exact extension witness. In particular, this is not a dead end for degree six.

## Exact SDP and necessity

1. Use the round-six Weyls `W_(u,v) = ω^(3 u·v) X^u Z^v` and the
   pairing `[z,w]=v·u'−u·v'`. Put `c_z=tr(ρ W_z)` for a trace-one
   rank-one projection. In each charge `q` form the formal monomial list
   `f_T=∏_(z∈T)c_z` for unordered triples `T` with sum `q`, including
   zero labels to pad lower degrees. For two such triples set
   `M_q[T,U]=y(−T ∪ U)` where `y(A)` is the average of the product over
   the symplectic action. This is a Gram matrix of the `f_T`, hence PSD.
   Weyl twirling kills cross-charge Gram entries by character orthogonality.
   Symplectic relabeling preserves products, adjoints and trace on the Weyl
   basis and hence preserves pure states, as checked in conference 6. The
   action of `−I` takes the complex conjugate of a moment, so `y` is real
   and `M_q` is real symmetric. Transitivity on nonzero charges gives two
   representatives, here `0` and `((0,0),(1,0))`. The number of triples
   is `(625²+3·625+2)/6=65417`: in the ordered list, identity fixes
   `625²`, each transposition fixes `625`, and each 3-cycle fixes one.
2. Set `y(0,…,0)=1`. For any opposite nonzero pair in the argument
   replace that pair by two zeros and multiply the resulting moment by
   `t=1/26`. This is exactly all applications of the SIC pin to moments
   of degree at most six; different choices of pairs give the same
   powers of `t` because one can cancel the minimum of the two sign
   multiplicities independently for each `{z,−z}`.
3. For multiplier `c_b` at total charge `q` put `p=q−b`. On unordered
   pairs `{a,p−a}`, define `r_a=a−p/2` and
   `K[a',a]=(2−1_(r_a=0)) cos(2π[r_a',r_a]/5)/25`. The swap-minor
   equation for the pair, multiplied by `c_b`, gives
   `(K−I) M_q[triples containing b,:]=0`, with the rows ordered by
   their pair representatives. This follows from the verified
   round-six Weyl expansion of left swap on `ρ⊗ρ`. The row with
   `a'=0` has exponent `[−p/2,a−p/2]=3[a,p]`; its equation, scaled by
   25, is precisely `c_b` times twisted purity. Thus both requested
   sets are imposed, and the multiplied purity equations need not be
   listed separately. Using `4 cos(2π k/5)=(4,−1+√5,−1−√5,−1−√5,−1+√5)`
   makes the implementation exact.
4. Every sextuple of sum zero is determined by five ordered columns.
   The RREF of the row space gives all relations among the columns;
   their alternating Gram then gives the pairing on their span. Equal
   records are equivalent under a symplectic map: the induced span
   isometry extends as follows. Split off nondegenerate pairs until
   only the radical remains. In the orthogonal complement of those
   pairs, choose dual partners `s_i` to a radical basis `r_i` using
   nondegeneracy, with `[r_i,s_j]=δ_ij`. Replacing `s_i` by
   `s_i−(1/2)Σ_j[s_i,s_j]r_j` makes their mutual pairings zero.
   Extend in the remaining nondegenerate complement by again choosing
   symplectic pairs. Matching the completed bases extends the span
   isometry.
   Permuting the six slots gives exactly the unordered orbit relation.
   The fast exact table first quotients row spaces by slot permutations,
   then quotients the form by the stabilizer of the representative row
   space. `team_sdp_r7_counts.py` independently applies Burnside to
   the ordered records. On rank `r`, a form occurs iff it is arbitrary
   for `r≤2`, nonzero for `r=3`, and nondegenerate for `r=4`: these
   statements follow by taking symplectic pairs in a four-dimensional
   symplectic basis and, as needed, taking remaining radical vectors
   from its orthogonal complement. For each fixed row space,
   Burnside counts the forms invariant under its induced change of
   basis; rank-four nondegeneracy is tested by the Pfaffian. Both
   programs obtain 18,207 orbits before substitution and
   `[1,0,0,4,18,318,17023]` residual orbits by degree `0..6` afterward.
   There are 17,363 nonconstant variables.
5. For the affine equations, classify `b` under the charge stabilizer
   and columns under the stabilizer of `(q,b)`, using exactly the
   ordered record above with the fixed labels prepended (and minimizing
   over the three column slots). The row operators are covariant under
   these groups, so checking *all* rows for one column from each orbit
   suffices. `team_sdp_r7_affine.py::exact_blocks` assembles 1,953,433
   scalar equations in factored exact form.

## Exact cone compression

Use the formal cubic monomial space at charge `q`, with basis `e_T`.
Send `e_T` to the projection of `W_a⊗W_b⊗W_c` on the symmetric
cube, where `T={a,b,c}`. This map is well-defined by simultaneous
permutation of the factors. Its kernel is **exactly** the span of the
lifted swap relations. To see this, a linear functional on the formal
monomial space specifies an ordered Weyl coefficient array with
permutation-invariant values. Form the corresponding operator by
summing the coefficient array against `W_−a⊗W_−b⊗W_−c` over all
ordered triples. Permutation invariance says it commutes with the three
swaps. Vanishing of the local swap equations says each left swap
fixes it. Commutation then gives the same on the right, so the
operator has symmetric support on both sides. The reverse implications
are immediate from the same expansion. The trace pairing with the
projected Weyls recovers the functional by orthogonality. Thus the
annihilator of the relation span is exactly the dual of the image,
which proves the kernel claim. In particular the affine equations
ensure the Gram form descends to that image; testing only the
compressed cones does not discard a PSD constraint.

In computational coordinates write `x_j=s+d_j`,
`s=(x_1+x_2+x_3)/3` and `Σ_j d_j=0`. There are 117 unordered centered
position triples (the same ordered-triple count with 25 points).
Symmetrizing gives the tensor product of the 25-dimensional center
and this 117-dimensional relative space. Simultaneous Weyls act only
on the center: they translate `s` and modulate it by `3v·s`.
Consequently operator charge `q` has one center matrix factor
(by Weyl orthogonality) and arbitrary `117×117` relative operator.
Surjectivity onto this image follows by extending each projected
operator by zero on the nonsymmetric cube and expanding in the
ordered Weyl-tensor basis. This gives compressed order 13,689 per
charge before splitting.

For symmetric `2×2` matrices `B` over `F_5`, the shear
`(u,v)↦(u,v+B u)` is implemented by a diagonal unitary with phase
`ω^(xᵀ B x/2)`. Both charges have `u=0` and are fixed. On the
relative operator coordinate between centered triples `d,d'`,
the shear character is the difference between
`Σ_j d_jᵀ B d_j/2` and `Σ_j d'_jᵀ B d'_j/2`. The Gram form is
orthogonal between different characters since it is invariant under
all shears. The 125 character-space sizes per charge are
`88×40, 89×12, 122×60, 130×12, 221×1` (order × multiplicity).
For each character, `team_sdp_r7_bases.py` supplies a basis consisting
of character projections of actual cubic monomials. The certificate
for independence reduces the unnormalized relative-matrix
coefficients in `Z[ω]` modulo 101 at a primitive fifth root. A
nonzero minor modulo 101 is nonzero in characteristic zero; the
dimension count shows that the basis spans. Unnormalizing orbit sums
just rescales relative-matrix coordinates by nonzero factors.

The symplectic coordinate changes `(u,v)↦(A u,A^−ᵀ v)` identify
equivalent character cones by congruence. We take all invertible `A`
at zero charge, and those with `A^−ᵀ v=v` at the nonzero charge.
To enumerate character orbits, identify a character with a
symmetric matrix `C` by the trace pairing `tr(BC)`. Then its orbit
is the congruence orbit `C↦A C Aᵀ`; using inverses describes the
same orbits. The script enumerates **5** cones at zero charge
of orders `88, 89, 122, 130, 221` and **16** at nonzero charge of
orders `88×4, 89×3, 122×5, 130×3, 221×1`.
Finally `M_q` is real, so conjugation maps the cone for `χ` to the cone
for `conjugate(χ)` without changing PSD. Including this equivalence leaves
the same five at zero charge and ten at nonzero charge, of orders
`88×2, 89×2, 122×3, 130×2, 221×1`, for **15 cones total**.

An entry in the cone for character `χ` between projected monomials
`e_T,e_U` is
`(1/125) Σ_B conjugate(χ(B)) M_q[T,S_B U]`: the two projections
reduce to one by invariance and idempotence. `team_sdp_r7_cones.py::cone`
streams these entries exactly in the basis `1,ω,ω²,ω³`, with common
denominator `125·26³`; it audits Hermiticity on sampled submatrices.
Together with `exact_blocks` and `make_basis` this describes the
whole reduced algebraic SDP, with no numerical rank decision or
numerical pruning required. It is an exact reduction, not an SDP
certificate.

## Runs and interpretation

All runs below used one computational thread; the commands are
`py -m analysis.team_sdp_r7_<name>` from the research directory.

| Script | Result | Wall seconds |
| --- | --- | ---: |
| `gram` | Exact triple sizes, purity-row identity, shear sizes | 27.590 |
| `counts` / `orbits` | Independent exact orbit counts and fast lookup replay | 2.297 / 4.445 |
| `bases` | Exact modular full rank in all 250 character spaces | 15.696 |
| `cones` | Reduced exact Hermitian assembly replay on eight order-12 submatrices | 27.896 |
| `affine --iterations 80` | Numerical LSQR; no PSD imposed | 34.921 prep + 23.774 solve |
| `screen` | Numerical fixed-trace/diagonal necessary check using the pin kernel alone | 2.184 / 2.198 |
| `spectrum --candidate analysis\team_sdp_r7_candidate.npy` | Numerical check of all 21 pre-conjugation cones at the affine candidate | 154.508 |
| `polish analysis\team_sdp_r7_candidate.npy --steps 3` | Numerical joint feasibility attempt on all 21 pre-conjugation cones | 155.183 prep + 110.719 solve/check |

The screen uses the ordered triple Weyls as an orthogonal
Hilbert–Schmidt basis scaled to unit vectors on the operator space.
The pinned ordered trace is the three-fold convolution of
`z↦t+(1−t)1_(z=0)`, evaluated at the charge. Its Fourier transform
is `25³` at the trivial character and `(1−t)³` otherwise, giving
the exact traces `4375/169` and `439375/17576`.
On the compressed support, a fixed-diagonal requirement cannot
exceed `trace·||projected basis vector||²` by the PSD trace bound.
The least observed ratio of that upper bound to required diagonal
was 4.846 (zero charge) and 43.62 (nonzero charge): no obstruction
from this check. This does not test the joint cones.

The 78-iteration affine solve had maximum numerical residual
`1.41e−14` (Euclidean residual `6.46e−13`). This does not prove
exact affine consistency, and it does not impose any of the cones.
To reproduce the input to `spectrum`, add
`--candidate analysis\team_sdp_r7_candidate.npy` to the `affine`
command. At that candidate four zero-charge cones and one nonzero-charge
cone had eigenvalues below `−1e−10`; the worst in the respective charges were
`−9.77e−8` and `−2.10e−7` in the selected bases. This candidate is not
a numerical extension witness at the displayed tolerances, and its
failure is not a proof of SDP infeasibility.

The joint attempt minimized half the sum of squares of the negative
eigenvalues, scaling each cone by its mean starting diagonal. It
projected each gradient into the approximate affine null space by LSQR
and took a one-dimensional descent step. In three steps the penalty
fell from `2.731e−3` to `2.662e−20`; the worst scaled eigenvalue
improved from `−4.931e−2` to `−1.642e−10`, with final maximum
affine residual `1.91e−14`. This is evidence for a numerical
near-extension, not exact consistency or PSD. No sign inference
about exact feasibility is justified at these tolerances.

## Bound and next step

Weyl Parseval gives `Σ_z |c_z|²=25`, so for the 624 nonidentity
labels Cauchy–Schwarz gives `Σ_(z≠0) |c_z|⁴≥24²/624=12/13`.
Adding the identity term and dividing by 25 yields `1/13`.
No greater bound was verified. For next round, use the polished
near-extension as the numerical seed (the script can save it with
`--output`). Eliminate the pin-implied kernel exactly in each of the
15 cones, solve the sparse affine system over `Q(√5)` to reconstruct
a nearby exact point, and verify the reduced cones by exact LDL or
certified spectral margins. If the pinned SDP
is verified infeasible, only then repeat with the pin lifted and
verify a dual gap. There is currently no justification to unpin.

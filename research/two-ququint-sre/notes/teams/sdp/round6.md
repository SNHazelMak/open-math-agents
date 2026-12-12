# Team SDP — round 6

**Best rigorous lower bound: 1/13.** At fourth order in the characteristic
function, adding the twisted purity equation *and all quadratic rank-one
minors* to the zero-/nonzero-charge PSD conditions does not improve the bound.
The apparent positive numerical gaps are solver artifacts, not bounds.

## Relaxation and why it is valid

1. Put `W_(u,v) = ω^(3 u·v) X^u Z^v`, where `3 = 1/2` in `F_5`, and
   write `c(z) = tr(ρ W_z)` for this section (the phase change relative to
   `engine/core.py` leaves `P` unchanged). With `[z,w] = v·u' - u·v'`,
   direct multiplication gives `W_z W_w = ω^(3[z,w]) W_(z+w)` and
   `W_z† = W_(-z)`. These operators have squared Hilbert–Schmidt norm 25
   and are mutually orthogonal: nonzero net displacement has zero
   diagonal, and nonzero net modulation with zero displacement has trace
   zero by character orthogonality. Thus `ρ = (1/25) Σ_z c(z) W_(-z)`.
2. For total label `q`, take one unordered pair `{a,q-a}` per row, and
   put `f_q(a) = c(a)c(q-a)`. The moment block is
   `M_q[a,b] = E[conj(f_q(a)) f_q(b)]`, so it is PSD. Here `E`
   averages over the symplectic action. This is legitimate: `W_z ↦ W_(Sz)`
   for a symplectic `S` preserves products, adjoints and trace, so the
   induced map preserves pure density matrices and the objective. `-I`
   implies the averaged moments are real. Under Weyl translations a
   product of characteristic variables is multiplied by the character of
   the total label, so inter-charge Gram entries are zero after twirling.
   The symplectic group is transitive on nonzero labels (extend any
   nonzero vector to a symplectic basis); only `q=0` and `q=(1,0,0,0)`
   need constraints. There are `(625+1)/2 = 313` unordered pairs each.
3. Every entry is an unordered four-label moment of total label zero.
   For an ordering `(a,b,c,-a-b-c)`, record the row space of the `4×3`
   matrix with columns `(a,b,c)` and the three pairings between those
   columns. The row space determines exactly the linear relations among
   the three vectors. If these records agree, the map sending the three
   vectors to their counterparts is a well-defined isometry on their span;
   by Witt's extension theorem for a nondegenerate alternating form, it
   extends to a symplectic automorphism of `F_5^4`. Conversely a
   symplectic automorphism preserves both records. Taking the minimum
   code over the 24 orderings therefore exactly identifies the orbits.
   The fourth label is determined by the first three. Write the resulting
   orbit moments as `y`. The objective is `(1 + 624*y_diag)/25`, where
   `y_diag` is the nonidentity diagonal entry of `M_0`, and `M_0[0,0]=1`.
4. Expanding `ρ²=ρ` in the Weyl basis gives
   `Σ_a ω^(3[a,q]) c(a)c(q-a) = 25 c(q)`. Pairing `a` with `q-a`
   gives real cosine weights and hence the linear null-vector equality
   `M_q h_q=0`, with the `25 c(q)` term subtracted at the pair `{0,q}`.
   This is the weaker SDP.
5. To add all rank-one quadrics, let `F` swap the two tensor factors.
   A rank-one `ρ` satisfies `F(ρ⊗ρ)=ρ⊗ρ`; conversely its computational
   entries are precisely the vanishing `2×2` minors. In any matrix-unit
   basis `F=Σ_ij E_ij⊗E_ji`; an orthonormal Hilbert–Schmidt change of
   basis leaves `Σ B_i⊗B_i†` invariant, so
   `F=(1/25) Σ_s W_s⊗W_(-s)`. Write `r_a=a-q/2`. Left multiplication
   sends the term indexed by `(a,q-a)` to `(a',q-a')` with phase
   `ω^[r_a',r_a]`: in the `W_(-a)⊗W_(a-q)` expansion the necessary
   shift is `s=a-a'`, and the product exponent is `3[s,q-2a]`.
   Pairing the representatives `r` and `-r` gives the real matrix
   `K_q[a',a]=(2-1_{r_a=0}) cos(2π[r_a',r_a]/5)/25`. Thus
   `K_q f_q=f_q` and `(K_q-I)M_q=0`. These are the lifted rank-one
   equations used in the stronger SDP.

## Solver run (numerical only)

The 29 orbit variables reduce to affine dimension 20 with the purity
equation, and to dimension 4 with the rank-one quadrics. For each charge,
the matrix commutes with every permutation induced by a transvection
fixing that charge. A fixed-seed self-adjoint linear combination of
these permutations gives a common block splitting by its eigenspaces.
Before pruning numerical zero blocks the orders were:

| Charge | Orders (multiplicities) |
| --- | --- |
| `0` | `1` (311), `2` (1) |
| `(1,0,0,0)` | `1` (11), `4` (74), `6` (1) |

Single-thread Clarabel runs (`analysis/team_sdp_r6_c4.py`, wall seconds):

| Equalities | Active cones | Prep | Solve | Returned objective | Reported gap from `1/13` |
| --- | ---: | ---: | ---: | ---: | ---: |
| Purity | 398 | 17.055 | 3.001 | 0.076923479847851 | +4.0292477e-7 |
| Purity + minors | 242 | 19.267 | 1.608 | 0.076924954390029 | +1.877467e-6 |
| Purity + minors + SIC face | 74 | 17.403 | 0.385 | 0.076923076923068 | −8.99e-15 |

All three statuses were `optimal_inaccurate`. Pruning and splitting
were numerical only. Logs: `analysis/team_sdp_r6_c4.out`,
`analysis/team_sdp_r6_c4_minors.out`, `analysis/team_sdp_r6_c4_flat.out`.

## Rigorous flat-face certificate

For pure states, Parseval for the Weyl basis gives
`Σ_z |c(z)|² = 25 tr(ρ²)=25` and `|c(0)|²=1`. Cauchy–Schwarz on
the other 624 entries gives `Σ_(z≠0) |c(z)|⁴ ≥ 24²/624=12/13`,
hence `P ≥ 1/13`. The relaxation itself also obeys this bound:
the zero-charge purity constraints imply
`Σ_(z≠0) M_0[0,z]=24 M_0[0,0]` when indexed by both `z` and `-z`,
and every such entry is the same by the orbit constraints. Thus
`M_0[0,z]=1/26`. Its PSD `2×2` principal minor implies
`y_diag ≥ 1/676`.

Set `M_0 = p p^T` with `p_0=1`, `p_a=1/26` for nonzero `a`.
The verifier `analysis/team_sdp_r6_exact.py` constructs the full
313-entry-per-side blocks without floating-point eigenspace splitting.
It builds exact equations in `Q(√5)` using
`4 cos(2π k/5) = 4, -1+√5, -1-√5, -1-√5, -1+√5` for
`k=0,1,2,3,4`. Checking one representative column of each orbit of
the generated little-group permutations suffices because each matrix
and its equations are invariant under simultaneous row and column
permutation. Exact RREF on the pinned face leaves two free moments
(zero-based indices 27, 28 in sorted orbit-code order); the certificate
sets them to `683/5000000` and `251/5000000`.

For the PSD check, the verifier scales each matrix by a positive integer
to clear denominators. It obtains a candidate monic polynomial `p(t)`
for the negative scaled matrix using a deterministic coordinate sample,
then checks annihilation exactly on entire representative columns.
Commutation implies annihilation also on every column in their
permutation orbits. All polynomial coefficients are checked nonnegative
in `Q(√5)` by sign comparisons and squaring; hence `p(t)>0` for `t>0`.
The negative scaled matrix has real eigenvalues by symmetry and cannot
have a positive eigenvalue, which proves PSD of the original block.
The witness attains `(1+624/676)/25 = 1/13` in both SDPs. It is a
pseudomoment witness, **not** a SIC state.
Run `py -m analysis.team_sdp_r6_exact` from the research directory.
The successful transcript in `analysis/team_sdp_r6_exact_psd.out`
certifies annihilators of degrees 2 and 12, respectively.

## Supplementary amplitude Gram test (numerical)

The same characteristic moments specify a four-copy matrix
`A = 25^-4 Σ_(a+b+c+d=0) y(a,b,c,d) W_(-a)⊗W_(-b)⊗W_(-c)⊗W_(-d)`.
For a physical state before averaging, the expansions give
`A = ρ^⊗4`, so its amplitude Gram matrices in bidegrees `(4,0)` and
`(3,1)` are the restrictions of `A` and its fourth-factor transpose,
respectively. They must be PSD. Translation covariance makes the
computational-label sums (with a minus on the transposed factor)
orthogonal blocks. Shifting all four labels by the same vector changes
the sum by four or two times that vector, respectively, and unitarily
identifies the 25 sum blocks. The zero-sum blocks restricted to the
permutation-symmetric factors have orders 819 and 2925.

The script `analysis/team_sdp_r6_amplitude.py` computes these blocks.
For each of the 63 displacement types under simultaneous invertible
linear position transformations, it Fourier-transforms over the first
three modulation labels; the fourth is their negative sum. For an
ordered input `x` and output `x-u`, the Weyl phase is
`ω^(-Σ_i v_i·(x_i-3u_i))`, so the FFT argument is the vector of the
first three position differences relative to the fourth, corrected
by the same differences of `3u`. The final basis consists of normalized
permutation orbit sums; the script checks Hermiticity and trace `1/25`
per block.

| Sector | Block order | Smallest numerical eigenvalue | Eigensolve wall time |
| --- | ---: | ---: | ---: |
| `(4,0)` | 819 | `4.67164262484e-5` | 0.060 s |
| `(3,1)` | 2925 | `1.00321669171e-5` | 4.801 s |

The single-thread test took 123.462 s in total;
`py -m analysis.team_sdp_r6_amplitude` reproduces
`analysis/team_sdp_r6_amplitude.out`. Both margins are positive for
the same pinned witness. Thus neither extra cone rules out the flat
face numerically. Unlike the characteristic Gram checks, these
spectral margins have not been certified exactly.

## Next

Try degree six in `c`, with charge blocks and SIC-pinned feasibility
first. Multiply both kinds of rank-one equations by one additional
characteristic variable before testing their moment null spaces.
For a separate exact cutoff on degree four, the positive amplitude
margins make an interval-verified Cholesky or exact
Clifford-block PSD test plausible.

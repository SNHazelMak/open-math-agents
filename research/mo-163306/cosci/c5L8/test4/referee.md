# Adversarial referee report: c5L8/test4 (H3)

Overall verdict: **accept** for the new local packet lemmas, but **no leaf is closed**.

## Mechanical screening

All figures below were reproduced with bundled GAP 4.16.1 and a timeout below 15 minutes.

- `run64.g`: 264 configurations; `RnotN=160`; `cliffBad=0`, `vanishBad=0`,
  32 packet-equivalent non-isomorphic triples; all aggregate values agree with the report.
- `run128.g`: 3172 configurations; `RnotN=1764`; `cliffBad=0`, `vanishBad=0`,
  424 packet-equivalent non-isomorphic triples (`pkRelAll=688`); abelianization and packet counts
  agree with the report.
- `s2_64.g`: 602 parent pairs, 76 isomorphic overgroup triples, 0 `s11` and 0 M/N isomorphisms.
- `s2_128.g`: 11471 parent pairs, 1102 isomorphic overgroup triples, 12 rank-3 `s11` cases,
  96 M configurations, and 0 M/N isomorphisms or packet equivalences.
- `s2_256.g`: sampled 7693 parent pairs; 1 rank-2 `s11` case, no-switching branch, 4 M
  configurations, and 0 M/N isomorphisms or packet equivalences.
- `cosci/c5L8/gen1/packets.g` reproduced the cand_10 packet arrays, zero packets, and square
  data. `cand10.g` reproduced its packet diagnostics.
- `evolve/evaluate.ps1` on `cand10_copy.g` returned 91.42857142857143, invalid as a witness:
  Case 2, size 8192, `MNmatch=0.9285714285714286`, `Gmatch=0.88095238095238093`.
  The otherwise identical `cand10.g` cannot be evaluated by the wrapper because its relative
  `Read("../../../lean/...")` is resolved from the wrapper's working directory. This is a
  packaging-only defect and does not affect C3 because the report correctly cites `cand10_copy.g`.
- The independent script `referee/lemmas.g` checked L0 directly on cand_10, Clifford/Vanish
  by counting x-invariant irreducibles rather than by calling `SwitchA`, the twisted-Brauer
  formula, and all 729 label assignments for the rank-two multiset dichotomy. It reported zero
  failures. The three candidate directions switched, as expected.
- `referee/transport.g` exhausted all 1102 order-128 triples identified as isomorphic and
  found no failure of characteristic-R transport on its applicable `s11` cases. A combined
  continuation into the sampled order-256 range hit its 14-minute timeout after completing
  order 128; the order-256 author search itself completed and is reported above.

## Claim-by-claim review

### L0 — accept

In the `s11` branch, `w` is central in N, `W/R` is pointwise elementary, and `W/R` is fixed
in the quotient by P, so `[w,x] ∈ R`. Since R is central the commutator is a homomorphism,
the lift is irrelevant, and `s11` says its kernel is exactly N. Thus the three nonzero images
are precisely the nonzero vectors of a plane.

### L1 — accept

The formula is the usual index-two Clifford orbit count, written with degree-generating
functions. Invariant characters extend twice, while a pair of noninvariant characters induces
to one character of double degree. Multiplying by 2 gives
`2F_G = tF_N + (4-t)A`.

### L2 — accept

If `χ ∈ Irr(N|λ)` is x_i-invariant, central character evaluation at w gives
`λ(z_i)=1`. Hence it vanishes off `Z⊥`; the report's sign is the correct one. The direct
irreducible-orbit checks found zero failures.

### L3 — accept

The accepted F8 fact `C_P(N)=Z(N)` makes R equal to `Ω1Z(G_i)` in the relevant branch, so R
is characteristic. An abstract group isomorphism therefore induces a single linear
permutation of R dual and transports every labelled packet. The report correctly assumes the
full leaf context; this is not an assertion that isomorphisms preserve the ambient notation
outside that context.

### L4 — accept

For rank two the packet multiset of the i-th line is `{B_k:k≠i} ∪ {C_i}`. Equality of the
three multisets gives exactly the two alternatives stated. The proof's cancellation argument
is valid; an exhaustive 3^6-label test also found no counterexample.

### L5 — accept

Apply the projection onto the λ-eigenspace of the translation action of R on class functions
and take the Brauer trace of x. Its trace in the irreducible-character basis is the number
of x-fixed characters above λ; in the conjugacy-class basis it is the stated class count.
Fourier inversion gives the no-switch criterion. The direct candidate calculation agrees.

### C1 — accept

Both complete small-order packet surveys reproduce exactly. The results support only
weakness of packet equivalence, not a contradiction: in particular packet-equivalent and
non-isomorphic G-triples occur 32 times at order 64 and 424 times at order 128.

### C2 — accept

All reported searches reproduce. The “witness minus M≅N” data contain no M/N packet
survivor among the 100 M configurations, and the single rank-two sample is in the
no-switching branch. This is consistent with CONTEXT and gives no evidence for affine
rigidity.

### C3 — accept

The cand_10 arrays reproduce from GAP. The exceptional packets and the inequalities
`32t^3 ≠ 8t^4` are correct, so L4 rejects it. Kernel packet equivalence being true explains
why the packet invariant misses the actual M/N involution defect.

### AFR — no_proof

No affine-fibre rigidity statement is proved. The packet arrays have no input from M, and R
is not intrinsically transported by an arbitrary isomorphism M→N. The proposed extension is
therefore unsupported.

### DE — accept

This is an accurate diagnosis. L1-L2 are ambient Clifford facts, while L3-L4 are consequences
of the already assumed G_i isomorphisms. Neither branch of L4 supplies a contradiction, and
there is no M-descent mechanism.

### W — accept

No new witness was supplied. Both candidate files duplicate cand_10 rather than a verified
witness.

## Leaf closure

**Whole leaves closed: 0 of 11. Residual CASETREE sub-cells closed: 0.**

In particular, no cell is closed in:

- O4.equalEven
- O4.equalMixed
- O4.strictEven.fullLarge
- O4.strictEven.partialOne
- O4.strictEven.partialLarge
- O4.strictMixed
- O6.plane.s1.eq
- O6.plane.s1.strict
- O6.line.evenEven.s1.big
- O7
- O2

L4 applies only to a rank-two plane `R=Z`, a hypothesis absent from the cited residual cells,
and in any case leaves two consistent branches. Thus the accepted packet lemmas are valid
local facts but do not advance the skeleton.

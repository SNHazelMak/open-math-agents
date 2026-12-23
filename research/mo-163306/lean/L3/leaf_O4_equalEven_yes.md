# leaf_O4_equalEven, cycle 2, YES direction

No score-100 witness. Best official score remains L2 `cand_10`, re-evaluated as
`yes_leaf_O4_equalEven/cand_1.g` at **93.57142857142857** (Case 2, `|P|=16384`,
`d=5`, MNmatch 12/14, Gmatch 1). The two failing EvInv slots are Omega
(2048 vs 1024) and the class-order histogram. Further probes did not move
either slot. The constructions that make `G1≅G2≅G3` by a order-3 automorphism
are killed, at the abelianization level, by the lemmas below.

## Shape forced by the branch

Work in Case 2 (`MN=P`, `P/D≅C4×C2²`, `M/D≅C2²`, `N/D≅C4`) with the
equal-weight constraints. Write `P=⟨D,x,y,t⟩`, `M=⟨D,x,y⟩`, `N=⟨D,t⟩`,
so `x,y` are the plane outside `N` and `t` generates the `C4` outside `M`.
Then `t^2∉M`, `t^4∈D`, and `x^2,y^2,(xy)^2∈N`. The three overgroups are
`G_x=⟨N,x⟩`, `G_y=⟨N,y⟩`, `G_{xy}=⟨N,xy⟩`.

Facts used from the evaluator filters (already proved upstream): `d(P)≥3`,
`class(P)≥3`, `class(N)≥3`, `|N'|≥16`, `|N'|<|P'|`, `|N/N'|≥32`, `d(N)≥4`,
`d(P)≤d(N)`, `C_P(N)=Z(N)`, faithful action of `P/N` on `N^ab`, `M'≠N'`,
`M'∩N'≠1`, `Ω1(Z(P))≤M`, `|P|≥8192`.

Two consequences for any search:

1. `t^2` cannot be a central involution. It lies outside `M`, has order 2
   whenever `t^4=1`, and a central involution is in `Ω1(Z(P))`, which must
   lie in `M`. So either `t` has order at least 8, or `t^2` is not central.
2. If an automorphism of order 3 cycles `G_x,G_y,G_{xy}`, it preserves `N`
   and acts on `P/N≅C2²` by the irreducible action. On `P/Φ` that forces
   `N/Φ` to be the unique invariant complement of that irrep. For
   `P^ab≅C_{2^k}^3` this `N` is `Φ⟨abc⟩`.

## Candidates

### cand_1.g — official score 93.57142857142857

`O4Plane([1,13,6,0,0,17,24,49,5,16,0,36],[0,0,0,0,0,0,0,0,0,0,0,3,0])`
from `lean/L2/yes_leaf_O4/strict.g`. `|P|=16384`, `ab=C4×C2^4`, class 3,
`d=5`, `|M|=|N|=4096`, both abelianizations `C4×C2^5`, both derived order
32, both centre order 8, both exponent 4, both Agemo order 64. Fails
`|Ω1(M)|=2048` against `|Ω1(N)|=1024`, and the class-order histogram with it.
Gmatch = 1. This is the best score.

### Not officially evaluated (probes; cannot beat cand_1)

- `probe_lift.g`: `SetPower` on `v=t^2` so `t` has order 8. Confluent,
  `|P|=16384`, but `exp(N)` jumps to 8 while `exp(M)` stays 4, and Omega
  is unchanged (2048 vs 1024). Extra invariant broken. Score would drop.
- `probe_vcomm.g`: multiplying one existing conjugate-by-`t` by `v`.
  Slots 2, 3, 8–12 are non-confluent. Slot 6 is confluent and leaves Omega
  and both abelianizations exactly as in cand_1. The slots that could put
  `t` into `Ω1(N)` (a commutator `[s,t]=v` with `s∈N`) are precisely the
  non-confluent ones.
- `probe_mat.g` / `probe_ut.g`: Sylow 2-subgroups of `GL(3,Z/8)`,
  `GL(4,Z/4)`, `GL(3,Z/16)` have order `≥2^21`. `UT(6,2)` has order
  `2^15`, elementary abelianization, no `C4` quotient. Not seeds.
- `probe_pq.g`, `probe_quot.g`, `probe_abdim.g`, `probe_c4z.g`: the
  σ-closed p-quotients below. All have Gmatch = 1 by construction and
  MNmatch killed by abelianization. A quotient small enough for the
  evaluator would score at most `10+45*(k/14)+45` with `k≤12`, and the
  abelianization mismatch already costs at least two slots, so it cannot
  pass cand_1.

## What the near-misses force

### The O4Plane square is not cancellable

In cand_1, `t^2=v` and every `(t g_i)^2` retains the `v`-coordinate, so no
generator translate of `t` is an involution. Putting `v` into `[d,t]` or
into `[g_i,t]` for `g_i` in the Frattini generators of `N` makes the
collector non-confluent. Powering `v` to order 4 makes `exp(N)=8≠exp(M)`
and does not move Omega. Inside this 14-generator collector, the Omega
defect is stable.

### C3-symmetric families die on abelianization

Let `σ` cycle three generators and fix any remaining ones, and let `N` be
the preimage of the unique `σ`-invariant subspace of `P/Φ` whose quotient
carries the irreducible `C3`-action (so `σ` cycles the three overgroups).
GAP enumeration of kernels (`probe_abshape.g`, `probe_c3inv.g`) gives:

| `P^ab` | `N/P'` forced by `σ` | every `C4`-kernel `M/P'` | match |
|---|---|---|---|
| `C4^3` | `C4×C2^2` | `C4×C4` | no |
| `C4^3×C2` | `C4×C2^3` (action order 3) | `C4×C4×C2` | no |
| `C4^4` | `C4×C4×C2^2` | `C4^3` | no |
| `C8^3×C2` | `C8×C4^2×C2` | `C8^2×C2^2` | no |

The matching `V4`-kernels that do exist in `C4^3×C2` (type `C4×C4×C2`) are
`σ`-invariant but `σ` acts trivially on their quotient, so they are not the
`N` of a `C3`-cycled triple. Up to conjugacy every order-3 automorphism of
these abelian groups is the coordinate cycle, so there is no other `C3` to
use.

Computed p-quotients confirm the full abelianizations, not just `*/P'`:

- `a^4` family, class-3 quotient, `exp(Φ)=2`: `N^ab=C4×C2^8`, `M^ab=C4^2×C2^4`.
- `a^8` family, `exp(Φ)=4`: `N^ab` has one factor `≥8`, `M^ab` has two
  (`probe_abdim.g`: `[2^6,4,4,8]` vs `[2^5,8,8]`).
- `C4^3×C2` family, `|Q|=2^30`, `exp(Φ)=2`: `N^ab=C4×C2^{12}`,
  `M^ab=C4^2×C2^7` (`probe_c4z.g`).

Quotienting by a subgroup of `P'` cannot add an invariant factor. It can
only shrink `N^ab`, which already has too few high-order factors, while
every surviving `M^ab` still surjects onto an `M/P'` with more high-order
factors. So the whole σ-closed power-commutator family, at every evaluator
order, has `M ≇ N`.

## NO-side lemmas

### Lemma 1 (exp(Φ)=2, diagonal `N`)

Let `P` be a finite 2-group with `P^ab≅C4^3` or `P^ab≅C4^3×C2^r`, `exp(Φ(P))=2`,
and `N=Φ(P)⟨s⟩` of index 4 (automatic when `d(P)=3`). Then `N^ab` has exactly
one invariant factor divisible by 4, while every normal `M` with `P/M≅C4`
has `M/P'≅C4×C4×(C2)^*`, so `M^ab` has at least two. Hence `M ≇ N`.

Sketch. `Φ/P'=Ω1(P^ab)` has exponent 2. The image of `s` is the diagonal
class `(1,1,1)` (or that class plus fixed order-2 coordinates), order 4,
and `N/P'=⟨s⟩+Ω1` has a single factor of order 4. With `exp(Φ)=2` the same
count passes to `N/N'`, as computed on the relatively free class-3 quotients
and stable under further quotients by subgroups of `P'` (those quotients
cannot create a new factor of order 4). On the other side, any surjection
`P^ab→C4` is nontrivial on `Ω1`, so its kernel `K` satisfies
`|K:K∩Ω1|=4` and `K≅C4×C4×(C2)^*`. `M^ab` surjects onto that kernel.

### Lemma 2 (no C3 repair)

Let `σ∈Aut(P)` have order 3, cycle the three overgroups of a normal `N`
with `P/N≅C2^2`, and induce the coordinate cycle on a direct factor
`C4^3`, `C4^4`, `C4^3×C2` or `C8^3×C2` of `P^ab`. Then `N/P'` is not
isomorphic to `M/P'` for any normal `M` with `P/M≅C4`. In particular no
such `σ` can be part of a witness with `exp(Φ)=2`.

Sketch. `σ` preserves `N` and acts on `P/N` by the unique irreducible
action, so `N/P'` is the preimage of the invariant complement computed in
`probe_c3inv.g`. Those subgroups are exactly the rows of the table above;
none of them appears in the list of `C4`-kernels. The matching `V4`-kernels
in `C4^3×C2` have trivial `σ`-action on the quotient, so they do not arise
as the intersection of a `σ`-orbit of overgroups. Every element of order 3
in `Aut` of these abelian groups is conjugate to the coordinate cycle
(the order-3 elements of `GL` on `P^ab/Ω1≅C2^3` are a single class), so
the table is exhaustive.

### Lemma 3 (O4Plane)

In the `O4Plane` collector with `t^2=v` not central and not in `M`, no
confluent assignment of a single commutator `[g_i,t]∈v·Φ` puts `t` into
`Ω1(N)`. Combined with Lemma 1, a witness is not a quotient of this
presentation.

Sketch. `probe_vcomm.g`: the eight slots that multiply an existing
conjugate-by-`t` by `v` are non-confluent except slot 6, which does not
change `|Ω1|`. `probe_lift.g`: giving `v` order 4 separates exponents
instead of Omega.

## Where a witness would have to live

Not in a `C3`-cycled `C_{2^k}^3` abelianization, and not in an
exponent-2 Frattini group whose `C4`-kernels all have more high-order
abelian factors than `Φ⟨s⟩`. The shapes where some (not `σ`-cycled)
`V4`-kernel is isomorphic to some `C4`-kernel are `C4^2×C2^2`,
`C4^3×C2`, `C8×C4×C2^2`, `C4^2×C2^3` and a few larger ones
(`probe_abshape.g`). A witness in those shapes needs the three overgroups
isomorphic for a reason other than an order-3 automorphism cycling equal
cyclic factors — the mechanism cand_1 already has (Gmatch 1) — together
with a square of `t` that is a product of involutions of `N` without
breaking confluence. That last step is exactly what the O4Plane collector
refuses.

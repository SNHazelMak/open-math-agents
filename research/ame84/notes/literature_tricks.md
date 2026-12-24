# Literature tricks for AME(8,4)

Living file (standing rule in `orchestrator/automation_prompt.md`): extract reusable techniques from each relevant paper; read
this before launching a proof or search cycle and cite the trick used. First pass 2026-12-21 (research agent `ame-lit-tricks`).
"Verified" = read in the source; "inference" = our extrapolation, not established.

## Tricks to try for C3 (twisted no-go), ranked

1. **Sector-aware symplectic SDP** (Jung 2026, pp. 4–8). Jung splits local non-identity Pauli pairs into equal / distinct-commuting /
   anticommuting relations, giving a level-one test with 170 free orbit sums and two families of 94 blocks. His positivity check adds
   10^-6 I, so unshifted feasibility is **not** established (verified). Adapt it keeping only symmetries that preserve the twisted-sector
   projector; impose support in V, not merely T-invariance of rho (averaging over the full local symplectic group or S_8 can erase the
   sector distinction, an inference). Relation to our closed routes: ours were diagonal LPs or unsymmetrised windows; this is
   a PSD block test with sector constraints.
2. **Five-party projector identities in a higher moment level** (Huber–Gühne–Siewert, arXiv:1608.06228, Eqs. 7–9). For an AME(8,4)
   state every 5-party reduction satisfies rho_A^2 = rho_A / 64 (its spectrum equals the complementary 3-party I/64); writing
   rho_A = 4^-5 (I + P_5) gives P_5^2 = 14 P_5 + 15 I. These are quadratic (second-moment) constraints, matching our planned
   "two-copy" route. Their qubit parity argument does not transfer automatically to ququart weights (inference).
3. **Exact dual extraction** (Anglès Munné–Huber, arXiv:2603.19901; repo ganglesmunne/SDP_bounds_on_quantum_codes_rational_certificates,
   `fun.jl:14-39,69-83`, `Selfdual-SDP.jl:108-125`). Block indices (i,j,t,p) and (a,k); high-precision solve, then `exact_solution`
   rounding into Q(sqrt3), then exact LDL^T verification. Their coefficients are qubit-specific and their self-dual certificates reach seven
   qubits, **not** eight ququarts (verified). Reuse their pipeline shape, not their tables.

## Tricks to try for search (existence), ranked

1. **Multi-cut polar iteration** (Rather et al., arXiv:2104.05122). Cycle through the 35 balanced flattenings, replacing each by its polar
   unitary / 16. Their AME(4,6) success needed reshuffling and partial transpose plus **carefully chosen near-permutation seeds**; the
   obvious classical seed failed. **Partly done by us:** Sinkhorn/RRR/polar on the AME(4,6) calibration (dead_ends r3s3); Jung reports
   alternating polar SVD minimum 0.121 (his metric, unverified). What remains untried: their seed-selection recipe applied to (8,4) seeds.
2. **Non-group-type error bases** (Fan et al., Nov 2026). Shift-and-multiply bases from Hadamard matrices and Latin squares lie outside
   every stabilizer exclusion; Fan et al. say they know no structured ansatz for them. This is a genuinely new family for us.
3. **Sparse / block phase ansätze** (Hontarenko–Życzkowski, arXiv:2610.17170). Phase-sensitive Hadamard blocks and sparse tensor
   patterns, not just classical supports.

## Sources

- **Fan et al. (Nov 2026)**, "AME states with local dimensions 8 and 16, a coupling rule for composite dimensions, and a confirmation that
  no qubit-pair stabilizer AME(8,4) state exists", https://maxxfan.github.io/aixmathxphysics/papers/ame-states/ame-states.pdf.
  Group-type stabilizer AME(8,4) reduces to qubit-pair; there is no [[8,0,5]]_4 stabilizer (re-confirms Ball–Moreno–Simoens). Their coupling rule gives
  an **odd** number of parties, so it is not a direct 8-party construction. Random-start continuous solvers plateau even where AME exists.
- **Jung (2026)**, Zenodo 24978729: forced weight vector (1,0,0,0,0,840,4620,21000,39075); level-one symplectic moment test
  (feasible only with a shift); unverified search minima.
- **Anglès Munné, Nemec, Huber**, arXiv:2408.10323; **Anglès Munné & Huber**, arXiv:2603.19901: Terwilliger-algebra SDP with exact
  certificates (non-additive ((13,1,6))_2 and ((19,1,8))_2 excluded; ((7,1,4))_2 recertified).
- **Ball, Moreno, Simoens**, arXiv:2401.06618: no ququart stabilizer [[8,0,5]]_4 (not arbitrary pure states).
- **Wójcik et al.**, arXiv:2603.18193: no canonical Z_d graph AME states for even d and n divisible by 4 (do not conflate with every
  finite-field stabilizer).
- **Cha**, arXiv:2603.13442: stabilizer AME across prime-power factors (does not split 4 = 2·2).
- **Shi et al.**, arXiv:2608.01011: AME(7,d) exists exactly for d ≥ 3; (8,4) is next.
- **Huber et al.**, arXiv:1708.06298: shadow inequalities (covered by our LP routes).
- **Rather et al.**, arXiv:2104.05122: AME(4,6) via iterative maps.
- **Hontarenko–Życzkowski**, arXiv:2610.17170: sparse/block AME constructions.

## Already done by us / redundant

- Shadow and weight-enumerator LPs, including T-orbit refined (b6f17083) and first-moment orbit constraints (882ce4b8).
- Stabilizer, graph, Z4 and CWS code censuses (approach #6): consistent with Fan, Ball and Wójcik.
- Unsymmetrised low-order moment SDP windows (d864d0e9), matching Jung's numerically feasible level-one test.
- Blind descent, Sinkhorn/RRR/polar calibration, saddle and path mapping.

## Daily check 2026-12-22
- **arXiv 2612.03319** (Dec 2026, RL circuit search): the AME(8,4) best is 68/70 four-party reductions maximally mixed (34/35 cuts), the stabilizer optimum for the qubit-pair register. This matches our 34/35-flat Clifford seed (dead_ends: floor 0.6753 when lifting the last cut). Not new for us. They also note no [[8,0,5]]_4 stabilizer and no AME(8,2) product route.
- Recent AME arXiv listings (analog preparation 2612.00509, AME(5,2) teleportation, real AME(4,6) geomagic square 2610.17170): no AME(8,4) content. Palomar: no new (8,4) entry. No new MathOverflow or StackExchange threads found.

## Daily check 2026-12-23
- **Palomar entry (2026-12-22), 'Universal Support, Purity, and Inter-Register Schmidt Rank Bounds on OQP 35 in Lean 4'**, theorem T5 (ame_composite_binary_purity_and_rank_8): for every AME(8, 2p) state, the 8-qubit register (one qubit per site, via C^{2p} = C^2 ⊗ C^p) has purity Tr(σ²) ≤ 3/16 and inter-register Schmidt rank ≥ 6. At p = 2 this is a **Lean-certified universal necessary condition for AME(8,4)**. Built with a coordinate-free Shor–Laflamme/Rains shadow engine. **Possible uses:** (a) an extra positivity constraint for C3 relaxations (register purity is quadratic in ψ; the twisted sector fixes a qubit-pair structure); (b) a search-lane filter (layered PTM / qubit-pair constructions must have register purity ≤ 3/16; H12 states could be checked). Not yet tested.
- arXiv: no new AME(8,4) papers (the export-API titles were mismatched again; checked abstracts directly). MathOverflow/SE: nothing new.

## Daily check 2026-12-24
- **arXiv 2612.37243 (P. Pandya, 22 Dec 2026), 'Absolutely maximally entangled states of fifteen qutrits do not exist'.** AME(15,3) passes the shadow inequalities and Scott's two-copy correlation tests, but on THREE copies two families of inequalities appear: one from three identical copies, one from two copies plus a complex conjugate. A positive combination cancels the undetermined expectation values and gives an exact contradiction. Equality in Scott's bounds is also excluded (except six qubits). **Highly relevant:** AME(8,4) also passes shadow and two-copy tests (Jung 2026; our LP/SDP results), and our C3 analysis showed the missing ingredient is positivity linking psi and conj(psi). **Next:** apply the three-copy method to AME(8,4) itself (root disproof if it works) and to the twisted sector (C3). Proof cycle launched 2026-12-24.

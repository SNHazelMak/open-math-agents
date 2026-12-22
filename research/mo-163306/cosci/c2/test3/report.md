# Report: H4 hybrid noncentral Frattini lift (cosci c2 test3)

Working folder: `cosci/c2/test3/`. Base group B = `cosci/c1/test1/cand_stem.g` (|B| = 4096, d(B) = 5), kernel isomorphism
phi = `ph1` from `cosci/c2/gen1/hybrid.g` (M1 -> N1 on pcgs images). Q = B / <a5,a7,a8,a10,a11,a12> = SmallGroup(64,194).

## Step 1. Seed module (COMPUTED, `s1_module.g`, `s2_setup.g`)
- Re-ran the gen1 seed screen: 1 quotient Q, 209 subgroup classes, 10 nontrivial phi-balanced transitive Q-sets; exactly one of
  degree 8 with w = x^2 acting nontrivially (class index 77). All three Z(G_v) lie in ker(B -> Q).
- The core of the point stabiliser is the stabiliser itself (all 8 stabilisers in M and N have order 4 and coincide), and both
  M and N have two orbits of length 4 on S.
- L = augmentation (sum-zero) submodule of F2[S], dim 7: indecomposable, NOT irreducible, all 7 composition factors trivial
  (so L is a uniserial-ish unipotent module; B acts through the 2-group Q).
- An explicit phi-semilinear module isomorphism Theta: L|_M -> L|_N (from an S-bijection beta with beta(s m) = beta(s) phi(m))
  exists and was checked on all generators of M.
- dim Z^2(B,L) = 100, dim H^2(B,L) = 30.

## Step 2. Linear phi-compatibility (COMPUTED, `s2_setup.g`)
Lifting phi to M~ -> N~ with L -> L given by Theta is equivalent to
Theta(t_M(c)) - t_N(c) in span(Delta), where t_X(c) lists the L-values of the 55 pc relators of M (power + conjugate) evaluated on
normal-form lifts of mpc (resp. phi(mpc)) in E_c = Extension(B, L, c), and Delta (rank 51) is the effect of changing the lifts
by elements of L (coboundaries). Linearity in c was checked (sum of three basis cocycles).
- W (100 x 385 matrix) has rank 62; the compatible cocycle space has dim 80; its image in H^2(B,L) has **dim 10**.
  So there are exactly 2^10 = 1024 extension classes in H^2(B,L) for which the fixed pair (phi, Theta) lifts.
  (Other choices of phi or Theta could give more; not explored.)

## Step 3. Enumeration of the 1024 compatible classes (COMPUTED, `s3_enum.g`, output `s3_enum.out`, data `s3_res.txt`)
All 2^10 classes of the (phi,Theta)-compatible subspace were built (|E| = 2^19) and the preimages G~_v of the three
overgroups were compared on [|Z|, abelian invariants, |G'|, |Agemo_1(G')|, d].
- d(E) distribution: 5 (Frattini, L <= Phi(E)) in 512 classes, 6 in 384, 7 in 128.
- Centre orders (|Z(G~_1)|,|Z(G~_2)|,|Z(G~_3)|) are always (8,16,8), (16,32,16) or (16,64,16): **G~_2 always has the larger
  centre** and no class has equal cheap G-invariants (0 of 1024). In the Frattini classes G~_2 also has abelianisation rank 6
  vs 5 and |G~_2'| = 2048 vs 4096.
- **DEAD_END (computed):** for the fixed pair (phi,Theta) the H4 seed cannot equalise the overgroups.

## Step 4. The central-lift obstruction delta_v over the whole H^2(B,L) (COMPUTED, `s4_delta.g`)
Since Z(G_v) acts trivially on L, |Z(G~_v)| = |L^{G_v}| * |ker delta_v|, with delta_v : Z(G_v) -> H^1(G_v, L) linear in c.
Here |L^{G_v}| = 2,4,2 and |Z(G_v)| = 8,16,8, so equal centre orders <=> rank delta_2 = rank delta_1 + 2 = rank delta_3 + 2
(this is the H4 "decisive conjecture" condition).
- The map c -> (delta_1, delta_2, delta_3) kills coboundaries (checked) and has image of dim 10 in the full 30-dim H^2.
- Rank triples over all 1024 delta-images: (0,0,0)x1, (0,1,0)x32, (0,2,0)x31, (1,1,1)x7, (1,2,1)x250, (1,3,1)x63, (2,2,2)x6,
  (2,3,2)x410, (2,4,2)x32, (3,4,3)x192. So **r2 = r1+2 = r3+2 occurs (126 of 1024 delta-images)** in the full H^2, i.e. the
  centre-order condition is satisfiable, but **never** inside the (phi,Theta)-compatible 10-dim subspace (there r2-r1 in {0,1}).

## Step 5. Random sampling of full-H^2 classes satisfying the centre condition (COMPUTED, `s5_sample.g`, `s5_samples.txt`)
3111 random cocycles were tried; 300 kept with d(E)=5 and r2=r1+2=r3+2 (equal centre orders). Among them, all G-invariants
were equal in **0**, and M~/N~ cheap invariants were equal in 0 (these classes are not phi-compatible). The first differing
G-entry was the abelian invariants in 295 cases. In every sample d(G~_2) > d(G~_1), d(G~_3).

## Step 6. Generator-rank formula (PROVED + COMPUTED, `s6_rank.g`)
In B: d(G_v) = 5,5,5 and dim [L,B] = dim [L,G_v] = 5, so L_B = L_{G_v} = L/[L,B] is 2-dimensional (COMPUTED).
PROVED (standard 5-term sequence for E/L): for X in {B,G_1,G_2,G_3}, d(X~) = d(X) + dim L_X - rank tr_X(c),
where tr_X(c) : (L_X)^* -> H^2(X,F_2), f -> res_X f_*(c). With L_X = L_B this gives d(X~) = d(X) + 2 - rank tr_X(c), and
L <= Phi(E) <=> rank tr_B(c) = 2. Sampling of 1500 classes: d(G~_2) > max(d(G~_1),d(G~_3)) in all 1361 Frattini classes.

## Step 7. A single invariant functional does not explain the asymmetry (COMPUTED, DEAD_END, `s7_f0.g`)
f0 = sum over the 4 cosets of L0 inside G_2's image is a nonzero B-invariant functional. The naive lemma
"Phi(G~_v) cap L <= ker f0" holds for only [79,98,71] of the 100 basis cocycles, so it is FALSE as stated.
The d(E)=7 subspace (the only place where the d(G~_v) were observed equal) has delta-rank triples
(0,0,0),(0,1,0),(1,1,1),(1,2,1),(2,3,2): r2=r1+2 never holds there.

## Step 8. EXHAUSTIVE decision over all of Z^2(B,L) (COMPUTED, `s8_psi.g`, `s8_psi.out`)
A single linear map Psi : Z^2(B,L) (dim 100) -> (transgression data for X = B,G_1,G_2,G_3 and both functionals in L_B^*,
modulo the change-of-lift perturbation spans) (+) (delta_1,delta_2,delta_3 modulo principal derivations) was built.
Since d(X~), d(E) and |Z(G~_v)| are functions of Psi(c) (Step 6 and Step 4 formulas), the whole of Z^2(B,L) is decided by
the 2^15 points of im Psi (dim 15; transgression part dim 8). Validation against direct computation of RankPGroup and
|Centre| in the actual extensions: **12/12** random classes predicted exactly (the first run's 9/12 was a decoding bug:
the width of quotiented delta rows; fixed).
Full table of (d(E), d(G~_1), d(G~_2), d(G~_3)) | (r1,r2,r3) over the 32768 image points is in `s8_psi.out`. Summary:
- d-patterns occurring: [5,5,6,5], [5,5,7,5], [5,5,7,6], [5,6,7,5], [5,6,7,6], [6,6,7,6], [6,6,7,7], [6,7,7,6], [7,7,7,7].
  **d(G~_2) >= max(d(G~_1), d(G~_3)) always, with strict inequality unless d(E)=7.**
- Frattini image points (d(E)=5): 29952; with equal d(G~_v): **0**; with the centre condition: 3172.
- d(E)=7 points (128): delta-rank triples only (0,0,0),(0,1,0),(1,1,1),(1,2,1): **centre orders always unequal**.
- **HITS (d(E)=5, equal d(G~_v), r2=r1+2=r3+2): 0.** Even allowing d(E) in {6,7}: no point has both equal d(G~_v) and
  equal |Z(G~_v)|.

**DEAD_END (COMPUTED, exhaustive):** for the 4096-stem control B and the unique balanced degree-8 seed module L, NO extension
E of B by L (any cocycle, not only phi-compatible ones, and any choice of Theta) has the three preimages G~_1, G~_2, G~_3
pairwise isomorphic: they are separated by the generator rank or the centre order. The asymmetry is structural: the point
stabiliser L0 lies in the image of G_2 only, so G_2 has the larger fixed space (|L^{G_2}|=4 vs 2) and the transgression into
H^2(G_2) has a larger kernel. Hence the H4 programme ("move L by the direction isomorphisms") cannot succeed with this module:
whether or not the isomorphisms G~_v -> G~_w move L, the groups are already distinguished by d and |Z|.

## Step 9. Scored candidate (COMPUTED, `s10_dump.g`, `cand_h4_frattini.g`)
A Frattini phi-compatible class (compatible class 5, e = [0,0,0,0,0,0,0,1,0,0]; cheap G-invariants
(|Z|,ab,|G'|,|Agemo G'|,d) = (16,[2,2,2,2,4],4096,16,5), (64,[2^5,4],2048,1,6), (16,[2,2,2,2,4],4096,16,5)) was dumped as a
19-generator pc presentation, |P| = 2^19, d = 5.
`pwsh -File evolve/evaluate.ps1 cosci/c2/test3/cand_h4_frattini.g 1200` ->
`{"score":76.43,"valid":false,"summary":"Case2 |P|=524288 d=5 MNmatch=1. Gmatch=0.476"}`.
MN-match = 1 confirms the compatible lift keeps M~ ~ N~ on all evaluator invariants; the G~_v are worse than in B (G1/G3 vs G2).

## Conclusions
- COMPUTED: seed lemma confirmed (unique balanced degree-8 Q-set; L 7-dim, uniserial-type with trivial composition factors).
- COMPUTED: (phi,Theta)-compatible classes form a 10-dim subspace of the 30-dim H^2(B,L).
- REFUTED (COMPUTED): the H4 decisive conjecture "a phi-compatible class with rank delta_2 = rank delta_1 + 2 = rank delta_3 + 2".
- DEAD_END (COMPUTED, exhaustive over Z^2(B,L)): no extension of B by L has pairwise isomorphic G~_v.
- PROVED: d(X~) = d(X) + 2 - rank tr_X(c) for X in {B,G_v} (since [L,X] = [L,B]); |Z(G~_v)| = |L^{G_v}| |ker delta_v|.
- Lesson: any coefficient module whose restriction to the three overgroups is not "balanced" in fixed points
  (|L^{G_v}| unequal) must be compensated by delta-ranks and transgression ranks simultaneously; here the same asymmetric
  subgroup (G_2 contains the point stabiliser image) drives both corrections in the same (wrong) direction.
  A future seed should require |L^{G_v}| and dim [L,G_v] to be equal for v=1,2,3 (e.g. a Q-set on which the three overgroups'
  images act with isomorphic restrictions), which the degree-8 seed violates (1,2,1).
- No witness. Score of the best candidate from this line: 76.43 (below the B control's 85).

Reproduction: the 79 MB workspace ws_s2.ws was deleted; regenerate it by running gen1/hybrid.g+check.g then s2_setup.g (which saves ws_s2.ws), then use run_ws.ps1 for s3-s10.

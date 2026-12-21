# H32b closed perfect-tensor cube (cosci b1ff2c77 H32) — session 1

## Plan
Build H32 exactly: vertex v=4x+2y+z of the cube carries T_v(a,b,c,d)=exp(i theta_v[a,b])/4 iff c=a+b, d=a+w*b over F4
(a exterior = party v; b,c,d bonds along x,y,z), each of the 12 bonds contracted through its own U(4) (U_e = U0_e expm(A_e)).
Job (`h32_cube.py`, 45 min, one process): controls -> 64 bond frames (identity, Fourier, F4 Clifford-type products; theta=0)
-> L-BFGS on smooth-max (beta 20,100,500,2000) of all 35 cut errors over the 320 component parameters, starts alternating
lifts of the 4 best frames (non-Clifford kicks 0.1/0.3/0.6) and Haar-random components, until 78% of the time ->
release the best network state to the full 4^8 space (smooth-max L-BFGS, beta up to 1e4). Logs floor, counts, quantiles,
fingerprints (cut errors, #cuts at max, Schmidt ranks, non-maximal pairs/triples) to `progress.log`, `results.json`;
best state (re-scored with engine) to `best_state.npy`, best network parameters to `best_network_params.npz`.
Job: `python -B teams/d143c3b2-e525-48b3-95a2-fe78699b0ee4/h32b-perfect-cube/h32_cube.py --seconds 2580 --seed 20261220 --frames 64` (from research/ame84).

## Findings (smoke, `smoke_progress.log`; reproduce: `python -B <team>/h32_cube.py --smoke --seconds 40 --frames 8`)
- verified (exact by construction, numerically confirmed to 2e-16): every vertex tensor is AME(4,4) for any phases
  (each pair of indices determines the other two; all three 2|2 flattenings are 16x16 unitaries/4).
- verified (exact enumeration over 2^8 vertex sides): every one of the 35 balanced exterior cuts has network min-cut
  capacity exactly 4 legs (= 256, full rank possible); no cut is capacity-obstructed.
- verified: contraction is a (4,)^8 tensor; tape contraction agrees with an independent brute-force amplitude sum
  (dev 3e-22); engine re-scores the incumbent at 0.46410161513775; analytic gradients match finite differences (1e-8 rel).
- numerical: with identity bonds and random phases the raw contraction norm is tiny (4.9e-4): heavy cancellation, the
  network is far from an isometry from components to state.
- numerical: frame screen (8 frames, theta=0): only 3 distinct values; best 1.7131 (all-Fourier bonds, 2 cuts at max,
  min Schmidt rank 204, all 28 pairs and 56 triples non-maximal); identity bonds give 3.873. One 20 s lift reached 1.59.
- conjecture: the perfect components do not transfer perfectness to the exterior; expect the network floor well above
  2*sqrt(3)-3 (cf. 0.54-0.68 for earlier perfect-component families). The job measures it.

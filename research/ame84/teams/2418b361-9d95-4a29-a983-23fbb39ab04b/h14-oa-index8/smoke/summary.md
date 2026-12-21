# H14 finite-search summary

Stage: complete

Controls: `{"max_error_discrepancy": 2.220446049250313e-16, "directional_derivative_residual": 6.064021507157236e-11, "generic_sparse_crosscheck": 4.440892098500626e-16, "generic_gradient_crosscheck": 3.342213888644167e-16, "value_and_gradient_ms": 15.639199991710484, "AME44_sparse_error_sq": 0.0}`

CLS0 diagnostic: `{"affine_binary_11": true, "rank_kernel": [11, 11], "distance": 2, "dual_distance": 4, "weight8_dual_words": [12495, 12699, 21845, 25806, 26010, 39525, 39729, 43690, 52836, 53040], "natural_pairing_oa": false, "nonzero_w8_on_natural_cut_masks": 1, "model_score": 0.46410161513775233, "restricted_score": 2.64575131106459}`

Codes verified: 5; distinct (rank, kernel) pairs: [(11, 11), (12, 7), (12, 9)].

Pairing counts (each scope counted exactly): `{"extended-Hamming/smoke-prefix": {"tested": 1000, "oa": 921, "surjective_only": 0, "not_surjective": 79}, "vasilev-random/smoke-prefix": {"tested": 2000, "oa": 942, "surjective_only": 976, "not_surjective": 82}, "vasilev-quadratic/sample": {"tested": 600, "oa": 375, "surjective_only": 197, "not_surjective": 28}}`.

Linear AGL orbits recorded: 0; matchings represented: 0.

Linear exact zero-pattern passes for the full census: None. In a surjective linear cut, each row's neighbors are a coset of the column fiber, hence rows have either identical or disjoint neighbors. Surjectivity on both sides makes every component K(8,8), and no non-surjective linear cut passes.

Explicit zero-pattern screens for retained supports: 6; passes: 3. The explicit nonlinear screen counts the fitting pool, not the full matching census.

Endpoints: 4; MK score and triple fingerprint matches: 0; independently confirmed hits: 0.

Histogram, edges [0, c-1e-6, c+1e-6, .50, .55, .60, .70, .85, 1, 16]: [0, 0, 0, 0, 0, 0, 0, 2, 2].

Best in family (including starts/iterates): 0.916796102968673.

Only a finite search; no numerical floor here proves non-existence.

## Best endpoints per support

- `c302-m10` (uniform-random-phase): max 0.916796102968673; mean 0.8732516983088634; triple defects `[[[0, 1, 2], 0.023446194021522312], [[0, 1, 3], 0.02984470459115445], [[0, 1, 4], 0.01496690382449296], [[0, 1, 5], 0.015262938566965176], [[0, 1, 6], 0.0239477682838021], [[0, 1, 7], 0.02960005394814063], [[0, 2, 3], 0.022742715952687793], [[0, 2, 4], 0.023617065036232912], [[0, 2, 5], 0.016719222806239824], [[0, 2, 6], 0.014587018034516432], [[0, 2, 7], 0.02900129822931891], [[0, 3, 4], 0.02294042052770976], [[0, 3, 5], 0.050226657247621716], [[0, 3, 6], 0.03019176824889678], [[0, 3, 7], 0.022155105217372833], [[0, 4, 5], 0.02398748101173136], [[0, 4, 6], 0.03401764055898379], [[0, 4, 7], 0.02502903950573154], [[0, 5, 6], 0.02301103782905862], [[0, 5, 7], 0.015017815663646045], [[0, 6, 7], 0.02204767575559255], [[1, 2, 3], 0.024548584225955017], [[1, 2, 4], 0.013792301057174416], [[1, 2, 5], 0.01931462999663718], [[1, 2, 6], 0.045984496315216256], [[1, 2, 7], 0.029087672705536905], [[1, 3, 4], 0.020993999708130866], [[1, 3, 5], 0.018284976149012352], [[1, 3, 6], 0.028250786179506306], [[1, 3, 7], 0.01800288672692093], [[1, 4, 5], 0.024495740711193675], [[1, 4, 6], 0.020843991576224494], [[1, 4, 7], 0.013612032716157522], [[1, 5, 6], 0.02183922872729973], [[1, 5, 7], 0.020048384434968813], [[1, 6, 7], 0.01962909583982411], [[2, 3, 4], 0.01878161445038166], [[2, 3, 5], 0.022828387142133665], [[2, 3, 6], 0.014472067907696428], [[2, 3, 7], 0.029762770221727818], [[2, 4, 5], 0.03315188697371064], [[2, 4, 6], 0.01450736531246579], [[2, 4, 7], 0.02323620001156257], [[2, 5, 6], 0.023103106196996508], [[2, 5, 7], 0.03648296861343581], [[2, 6, 7], 0.01082128294719239], [[3, 4, 5], 0.02455794336364063], [[3, 4, 6], 0.020242117430479153], [[3, 4, 7], 0.016419070933699736], [[3, 5, 6], 0.03351467171564978], [[3, 5, 7], 0.019636206174155485], [[3, 6, 7], 0.024697145500844196], [[4, 5, 6], 0.041617199187954534], [[4, 5, 7], 0.026095667780558225], [[4, 6, 7], 0.026022007742149775], [[5, 6, 7], 0.025597697448362232]]`.

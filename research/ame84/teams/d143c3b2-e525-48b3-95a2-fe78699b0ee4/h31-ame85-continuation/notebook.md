# H31 — AME(8,5) dimensional continuation

## Plan and reproduction

From `research\ame84` use the requested Python 3.12 interpreter (`python` below) with four BLAS threads:

```powershell
$env:OPENBLAS_NUM_THREADS='4'; $env:MKL_NUM_THREADS='4'; $env:OMP_NUM_THREADS='4'
$job='teams\d143c3b2-e525-48b3-95a2-fe78699b0ee4\h31-ame85-continuation\h31.py'
python -B $job --smoke
python -B $job
```

The smoke run uses two discard directions and at most one L-BFGS iteration per fit; only the last command runs the full unattended job. Verify the parent exactly by finite-field rank and independently with the engine. In orders `01234567` and `73516240`, screen all five coordinate and five Fourier discards per site, normalize, and refine the best at each profile using a smoothed maximum of squared cut residuals on the smaller side. Continue from the best true-max iterate, not necessarily the last smooth-objective iterate. Use the last quarter for equally budgeted unrestricted ququart polish of the continuation endpoints and the best direct controls (same parent, no intermediate descent, including both matched discard recipes). The incumbent is a control, never an optimizer start. The final checkpoint threshold is strictly below the record; the separate tournament flag requires a `1e-6` margin. `progress.jsonl` records decisions, fits, independent final-space scores, counts, and all endpoint triple fingerprints. The reported floor is only the best visited state.

## Controls and findings

- **Verified (exact):** The specified graph has rank four over F5 on all 35 cross-adjacencies. For rows with different labels, the inner product is a sum of a nontrivial finite-field character, hence zero; each row has the same norm. Reproduce: `python -B $job --smoke`, `parent_control`.
- **Verified (re-scored):** `Problem(8,5).metrics` gives `5.680109699865464e-14` for that parent. The allowed incumbent control gives `0.46410161513775494` in `Problem(8,4).metrics`, with eight non-maximal triples. Reproduce: `python -B $job --smoke`, `parent_control` and `incumbent_control`.
- **Verified (exact):** Any first single-site rank-four coisometry is rectangular-perfect: the smaller side contains that site on all 35 cuts, and replacing its identity factor by a rank-four identity yields an unnormalized marginal `I/625` on 500 dimensions. Postselection probability is `4/5`, leaving `I/500`. **Numerical:** Coordinate site 0 and Fourier site 7 controls had maximum rectangular errors `4.12e-14` and `1.62e-14`. Reproduce: `python -B $job --smoke`, `first_compression_control`.
- **Verified (exact):** After discarding coordinate zero at sites 0 and 1 without descent, the `0245|1367` cut has error `1/2`. Its cross-adjacency maps the row difference `(0,4,0,1)` to `(1,0,0,0)` over F5. The retained column labels are restricted only on their first coordinate; character orthogonality therefore leaves the diagonal and precisely four off-diagonal entries per row, from the nonzero multiples of that difference. The row-label constraint does not discard any of those four rows, because the difference starts with zero. In the dimension-scaled Gram the diagonal is 1 and the four off-diagonal magnitudes are `1/4`, giving mean squared row error `1/4`. **Numerical:** The witness cut measured `0.49999999999999045`. Reproduce: `python -B $job --smoke`, `second_compression_witness`.
- **Numerical:** The normalized rectangular Gram gradient matched a central difference to `9.81e-12` absolute on a mixed-size complex tensor. Reproduce: `python -B $job --smoke`, `gradient_control`.
- **Verified (re-scored):** The 74-second smoke run completed both orders and two direct controls. Continuation reached `0.7371592770418252` (15 engine measurements); direct compression reached `0.7638718685837567` (9). All six non-reference endpoints had 56 triples above `1e-3`, versus eight for the incumbent. Neither smoke result was a record or establishes a floor for the full job. Because stages are time-capped, smoke values may vary with throughput. Reproduce: `python -B $job --smoke`, `floor` and `endpoint` in `smoke.jsonl`.

## Unattended result

- **Verified (re-scored):** Best observed max_err `0.7040900683025493`; group floors `{'continuation': 0.7047959602833888, 'direct': 0.7040900683025493}` after engine measurements `{'continuation': 92, 'direct': 155}`. Below record: `False`; tournament margin met: `False`. Endpoint and best-state triple fingerprints are in `progress.jsonl`. This is not a lower bound. Reproduce: `python -B teams\d143c3b2-e525-48b3-95a2-fe78699b0ee4\h31-ame85-continuation\h31.py`.

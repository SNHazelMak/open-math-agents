# H12 deep — round 2

From `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$t='teams\2c1dc724-ce1b-4db9-bf14-2180394cdb6a\h12-deep'
& $py -B "$t\search.py" --dry
& $py -B -c "import sys;sys.path.insert(0,r'$t');import search as s;s.start=min(s.now(),s.start+46);s.end=s.start+60;s.run()" --dry
# Timed command (workflow only)
& $py -B "$t\search.py"
```

Plan: seed 12002. Draw up to 12,000 codes each at k=3,4; canonicalize cut-supported commuting words modulo the stabilizer before constructing logical bases. Deduplicate by weight enumerator and sorted per-cut intersection cardinalities over all 70 orientations. Sample code pairs in alternating rank blocks, 500 distinct random alignments per selected pair unless time expires. No Clifford tie-break. Screen with nine smooth minimax iterations, rerank up to 36 per rank, then optimize ten finalists per rank from ten starts each (screen, three perturbations, five Haar, transfer). Cap tangent updates and polar-retract by SVD. Apply epigraph SLSQP in refreshed Cayley charts spanning near-active gradients, retaining improvements only after checking all 35 surrogate constraints. Release the best five twice, with angles 0 and 0.12 toward shared_best if present, otherwise the evo incumbent, via normalized L-BFGS at beta 320 and 1280. The incumbent is not entered as a candidate. Checkpoints every 90 seconds during iterations and at stage boundaries; deadlines include imports. All reported candidate scores use `Problem(8,4).metrics(a)["max_err"]`. Prior round code kernels copied from the explicitly designated `h12-layered-ptm`; no prior arrays loaded.

- **Numerical (first dry command):** imports consumed 62.29 s of the 60 s deadline; exit after 63.75 s. No optimization in this attempt. The second command allowed up to 46 additional seconds for import; both tests together took about 170 s. Timing affects which stages and starts are reached. See `dry\progress.jsonl`.
- **Verified (exact, both commands):** for the first accepted sample of each rank, direct commutation filtering and logical labeling matched the pilot nullspace construction on all 35 representative cuts.
- **Verified (engine re-scored, second command):** one k=3 self-pair alignment reached 0.7972004716472304 in-family; unmixed release reached 0.7947952104194307, angle 0.12 reached 0.8010956375524592. The smoke winner was copied to `best_state.npy` and protected by metadata, not loaded as a warm start. The short run did not complete the chart derivative check or exercise k=4 optimization. No evidence of a better basin from this comparison alone.
- **Conjecture (timed command):** short logical minimax may rank alignments more effectively than tied Clifford counts. The sample is not exhaustive and does not establish a lower bound.

- **Numerical (timed command):** {'samples': {3: 12000, 4: 12000}, 'codes': {3: 22, 4: 95}, 'alignments': {3: 4960, 4: 4500}, 'starts': 200, 'polished': 20}
- **Verified (engine re-scored, timed command):** family {3: 0.7023193027122067, 4: 0.6886922507950052} releases [{'label': 'release_0_0.0', 'max_err': 0.6745959442467229}, {'label': 'release_1_0.0', 'max_err': 0.6787882240436134}, {'label': 'release_2_0.0', 'max_err': 0.6700384556738426}, {'label': 'release_3_0.0', 'max_err': 0.6766055876204292}, {'label': 'release_4_0.0', 'max_err': 0.6817671761631887}, {'label': 'release_0_0.12', 'max_err': 0.6605363281474321}, {'label': 'release_1_0.12', 'max_err': 0.6690581100768668}, {'label': 'release_2_0.12', 'max_err': 0.6643379481979024}, {'label': 'release_3_0.12', 'max_err': 0.6697403629338162}, {'label': 'release_4_0.12', 'max_err': 0.6755188729482496}] overall 0.6605363281474321

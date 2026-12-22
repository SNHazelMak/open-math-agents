## Session 1 — 2026-12-21, sparse-blocks

**Plan.** Adapt Hontarenko & Życzkowski [§§4.1–4.3, Table 1 and §7.4](https://arxiv.org/html/2610.17170v1) (two-unitarity, mixed block sizes and coherent Hadamard phases) and their ref. 27, Helwig & Cui [Thm. 2(a)](https://arxiv.org/html/1306.2536v1) (MDS support). Neither is a direct recipe for eight ququarts. The following dihedral lift is our adaptation, not a claimed construction from the papers. The previous sparse-blocks folder was absent. Reuse the authorized round-one `polar.py` functions directly, not its seeds or calibration.

**Verified (exact).** Write the order-16 dihedral group as rotations and reflections. For each table p in `MAPS`, p and b ↦ b p(b) are permutations. The 256 tuples (a,b,ab,ab p(b)) project bijectively onto each pair: e.g. the last pair determines p(b) by left division and hence b and a. `officer` checks all six projections for each generated table. Arbitrary cell phases preserve all three grouped unitarities. Apply separate local unitaries on C and D: permute into blocks of sizes 1, 2 or 4, use normalized Walsh matrices with independent order-four deformations on odd rows and columns 2,3, then map each block to a transversal of split coordinates and apply output phases. Rows of opposite parity cancel on each two-column half separately, and same-parity phases cancel in their inner product. Thus the three grouped cuts are still exact before release. The other 32 cuts need optimization.

**Verified (exact).** Because AB and CD each label cells uniquely, there are no collisions after spreading C,D; support size is the product of the two sums of squared block sizes. Mixed: 48 × 38 = 1,824. Wide: 54 × 48 = 2,592. Neither divides 65,536, excluding subgroup cosets regardless of site relabeling. No bilinear high-row construction is used; all 70 four-site high-bit projections are additionally required to contain all 16 patterns. This is not a general full-rank guarantee.

**Plan (optimization).** Optimize 64 tied cell phases, output and Hadamard phases plus 96 randomly partitioned support phases that may break grouped unitarity. The squared constraints consist of constant row/column contributions plus four times the real contribution per distinct rectangle, scaled by 256. Check directional derivatives and agreement of the maximum squared constraint with the engine at seed and epigraph endpoint. Smooth-max L-BFGS at inverse temperatures 10 and 100, epigraph SLSQP, five relaxed polar sweeps, then exact restricted quartic SQP. Every reported score uses `Problem(8,4).metrics`; `summary.json` gives stagewise minima and medians over completed trials only. Trials restart deterministically; `progress.log` appends. A tie is flagged within 1e-10 with absolute overlap, not treated as a discovery.

**Reproduction** (PowerShell from `research\ame84`, one BLAS thread inside the job):

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$team='teams\743b3b74-9be9-4ee9-8727-1a8c1b144745\sparse-blocks'
Push-Location $team
& $py -B -c 'from blocks import *; print([(f,t,len(officer(np.random.default_rng(840317),f,t)[0])) for f in FAMILIES for t in range(3)])'
Pop-Location
& $py -B "$team\blocks.py" --seconds 60
Get-Content "$team\summary.json"
# Workflow run instead of dry run:
& $py -B "$team\blocks.py" --seconds 7190
```

**Numerical (pilot).** Before adding support-phase release, the first five attempted initial-to-epigraph maxima changed by less than 1e-14, despite solver success. See `Select-String -Path "$team\progress.log" -Pattern 'phase status' | Select-Object -First 5`; reproduce the pilot by omitting the release section between the grouped assertion and the beta loop. This is not a lower bound. The same first mixed seed improved from 1.145644 to 1.033247 with release.

**Verified (engine re-scored, final 60-second dry start).** At 20:25:30 Pacific, mixed n=2 polished min/median 0.8581051662 / 0.8676366047; wide n=1 0.8630922631 / 0.8630922631. The second wide trial reached phase fitting only. All four phase SLSQP runs stopped at the iteration limit (status 9), so no phase convergence claim. Restricted SQP succeeded for all three completed trials. The only saved best was the normalized incumbent, 0.46410161513775677 with overlap 1 within roundoff. No improvement. Wall time may change how many trials finish; the 60-second budget is checked between sweeps and trials.

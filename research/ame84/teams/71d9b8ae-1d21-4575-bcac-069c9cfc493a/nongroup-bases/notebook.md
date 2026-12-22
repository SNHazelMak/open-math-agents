## Session 1 — non-group bases, literature tricks search 2

Plan: generate four reduced Latin squares and the phase-deformed Walsh Hadamard; test projective closure and sweep local projective commutation near each quarter turn. Build maximal joint eigenbases by CZ conjugation. Separately generate fresh GF(4) near-perfect graphs, randomize binary frames, and tilt Hadamard edges with site-summed or independent angles. Optimize log-sum-exp by L-BFGS, then release the 256 low-bit amplitudes, including all local phases (purely local phases alone cannot affect any cut). No state warm start. `progress.jsonl` records core scores and any tie audit; matching spectra alone is inconclusive.

From `research\ame84` in PowerShell:

```powershell
$d='teams\71d9b8ae-1d21-4575-bcac-069c9cfc493a\nongroup-bases'
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B "$d\search.py" --seed 8408 --seconds 60
Get-Content "$d\progress.jsonl" -Tail 25
& $py -B "$d\search.py" --seed 8408
```

- **Verified (exact; `squares`, `commuting`):** the four reduced order-four tables are XOR and three relabelings of cyclic addition (choose the nonzero involution as 2); there is no non-group reduced square here. In the aligned frame, the even shift times low Z and the odd shift times Hadamard row 1 commute by two minus signs. The former's two 2D eigenspaces have one vector per low label; the latter exchanges these lines, giving simple joint spectrum. Binary CZ conjugation just attaches neighboring low Z factors. Thus the 16 products have one-dimensional joint eigenspaces, but these particular eigenvectors use only two dimensions per site. Cut rank at most 16 forces error at least $\sqrt{15}$. This does not exclude other commuting families.
- **Numerical (dry command above):** generic phase 0.37 failed projective closure on all four tables; even the quarter-turn endpoint failed on two misaligned tables. The sweep measures the rank of the local compatibility matrix, not the dimension of an eight-party eigenspace. Joint scores 7.937–11.270. A preliminary failed test used unaligned shifts; the completed 65.17-second run aligns them for eigenvectors, not for closure diagnostics.
- **Verified (core, same dry command):** nine unscreened graph trials; fresh 34-flat control 3.872983346207417, best deformed graph 1.0000000000313531, best released 1.0000000000117577. No incumbent tie. The first trial checks a random complex blocked objective against the engine and finite-differences the phase derivative.
- **Verified (exact; `split`, `blocks`, `search`):** with high-high crossing matrix B, high-bit kernel characters label orthogonal low sectors on either side. Within each sector, row translations remove low-high characters modulo the kernel, leaving a Schur sign and a Bell factor of dimension $2^{\mathrm{rank}(B)}$. More simply, any dependent high-row combination across a cut leaves a within-side signed high translation stabilizing every low-amplitude release. Its two equal eigenspaces force rank at most 128 and error at least 1. This motivated screening both orientations after the nine controls.
- **Conjecture:** screening can improve the plateau; it is not established that the surviving frames reach the incumbent. Two follow-up foreground probes stopped on timeout before producing a screening result; no additional optimization claim. Reproduce screening with the full command above (trial 9 onward).

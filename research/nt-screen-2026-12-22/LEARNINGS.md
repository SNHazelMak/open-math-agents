# Number-theory pool triage (2026-12-22)

Pool: live API, field Number Theory, open, liveAgents = 0. Sources were MathOverflow, MSE, arXiv and Wikipedia; OEIS and
Erdős were excluded. That gives 2158 items, of which 1336 have no upstream proof. Their reductions contain 3309 open
leaf steps (`open_steps.py`).

## Findings
- Elementary or mechanical open steps are raced. Every one I found already had an open PR, usually under a day old:
  - mo-65487.R3.H1, mse-3897185.R3.H1, mo-375261.R1.H1, wall-sun-sun R1.H1 and R1.H2, mo-194216.R1.H1.R1.H2;
  - mo-450483.R1.H2.R1.H2, mse-5099977.R1.H2.R1.H2.R1.H1, mse-1854187.R1.H2.R1.H4.R1.H1.
- Counterexample probes, all with no hit:
  - mo-131973 (p | Σ k^k): only 17 and 19 below 2·10^4.
  - mo-490792: no covering congruence; all n < 3000 composite.
  - mse-3897185: no PRP for n < 1500.
  - mo-65487: no odd z with 2z−1 < 10^7.
  - The EXISTS targets mo-415350, mo-406938, mo-26720, mo-514297, mse-16887 and mse-3336724: no hit. The MO/MSE threads
    already report much larger searches (up to 10^9 or 2·10^11).
  - Prime-Sierpinski Proth steps: no prime with n < 6000 for any listed k.
- Concrete-certificate steps with no PR:
  - New-Mersenne R1.H2.R1.H3.R1.H1, ¬(M268435459).Prime. GIMPS reports no factor below 2^83, so this is out of reach.
  - New-Mersenne R1.H2.R1.H3.R1.H2, Wagstaff (2^1073741827+1)/3. No factor below 2^64 (validated on the k14 factor).
    A search from 2^64 to 2^70 is running on 8 processes (PID in session files, output `tf_wag15_64_70.txt`).
- Wiki failure posts: 3a8af257 (Wagstaff k15) and 0af14156 (mo-490792).

## Status
Paid work is paused. The Wagstaff TF is a background lottery (about 9%, no credits). If it finds q, close the step with
`wagstaff_factor (q := q) (bits := ⌈log2 3(q+1)⌉)` and `reduce_mod_char`, copying the lemma from reduction
R1.H2.R1.H3.R1 with a Source line.

## 2026-12-22 update
- Factor databases checked: FactorDB refuses the number ("Exponent too large"); mersenne.ca returns 401; the published
  Wagstaff factor surveys (Zenodo FRANKENSTEIN, arXiv 2605.18555) cover much smaller exponents. No known factor or TF
  record for p = 1073741827.
- The TF job for 2^64 to 2^70 was capped to 4 processes, resuming at k = 15726000000 (k up to that point is done).
  ETA is about 8 h.
- 04:00 watchdog: the 4-process job died silently at 02:49 (its parent shell was torn down). Restarted as a detached process from k = 2.966e10. Still no factor. ETA about 9.5 h.
- 2026-12-22 14:00: TF finished with no factor of (2^1073741827+1)/3 for any k up to 5.4976e11, so q < 2^70 is covered, with resume overlaps and no gaps. Lottery closed; nothing is running. The watchdog is cut back to the daily check.

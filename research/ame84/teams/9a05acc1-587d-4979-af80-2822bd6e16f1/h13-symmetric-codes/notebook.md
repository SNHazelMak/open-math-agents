# Session 1 — H13

Plan: validate the incumbent binary code and the prescribed D8 lift before releasing an encoded minimax search. Stop on any failed mandatory control; do not silently substitute a different group action.

Reproduce all findings from `research\ame84`:

```powershell
& C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe -B teams\9a05acc1-587d-4979-af80-2822bd6e16f1\h13-symmetric-codes\h13.py
```

The program appends to `controls.jsonl`; exit 2 means the required uniform reflection lift does not exist.

- **Verified (exact):** The binary parts of the 13 canonical generators in `model.py` commute, span 8,192 distinct words, have minimum site weight 5, and are preserved by bare π.
- **Verified (exact):** Zero of the 720 local symplectic transformations applied identically at every site preserve this code under the prescribed reflection. The number preserving respectively 0, 1, 2, or 3 of the 13 specified generators is 692, 4, 22, and 2. None preserves four. The enumeration constructs all ordered images of the basis preserving its symplectic Gram matrix, then checks each reflected generator against the entire span. Sign choices cannot change this binary test.
- **Verified (exact):** Relaxing uniformity to one transformation per π-orbit gives exactly one ordered pair of lifts of the binary code. Images of labels `(1,2,4,8)` are `(8,4,2,1)` at the even sites and `(10,4,2,5)` at the odd sites, where the low two bits encode X and the high two encode Z. The check joins all 720 even-site and 720 odd-site possibilities by equality of their 13 generator residues modulo the code. This explains why the site-dependent symmetry does not pass the uniform control.

No manifest was released, no numerical search ran, and no new state is claimed. This is a contradiction in the required action/control, not an obstruction to AME or to the corrected search.

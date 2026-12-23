# D-compute independent checks

See the [referee report](../referee_v1.md) for C1–C7, proofs and limitations. To reproduce the checks, from the `D-compute` directory in PowerShell:

```powershell
py -B -X utf8 verify.py
py -B -X utf8 explore.py --small-m 50 --huge-exp 12 --huge-trials 2 --exhaustive-max-digit 5 --exhaustive-max-h 400 --forward-kmax 1 --steps 60 --json referee_v1\mining-check.json | Out-Null
py -B -X utf8 referee_v1\backward.py
py -B -X utf8 referee_v1\forward.py
py -B -X utf8 referee_v1\rerun_forward.py
py -B -X utf8 referee_v1\audit.py
```

`backward.py` requires SymPy. Run without `-O`; all checks use assertions. The two forward programs use independent implementations; `rerun_forward.py` runs the submitted `explore.orbit` in bounded batches.

# H31 — session 1

Plan: regenerate both `_NEAR_GRAPHS[4]` tensors. Choose three sites from one bad half and two from the other, move the quintet first, and diagonalize one of the five projective lines by simultaneous local Pauli eigenbases. Start with cubic bit phases and triple Pauli rotations, or fit the incumbent via alternating row phases and unitary Procrustes. Optimize the other 30 squared defects by log-sum-exp L-BFGS, then epigraph SLSQP in repeatedly refreshed active-gradient spans (accept only improvements over all cuts). Release the two best endpoints of each four-start batch, blending fitted starts by angle 0.12 toward the incumbent. Production includes imports in 5400 seconds and checkpoints at most about 115 seconds apart. `summary.json` initially mirrors the dry run; production replaces it.

Reproduce from `research\ame84` in PowerShell:

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$s='teams\e143d89b-c351-4274-816b-3e991d2830e3\h31-protected-cuts\h31.py'
& $py -B $s 60
& $py -B $s 5400
```

- **Verified (exact):** A flat four-site subset of the quintet excludes a nonidentity stabilizer supported there, so projection of the 16-element quintet subgroup onto each site is injective. The chosen line imposes two independent binary parity constraints on the five digits, leaving 256 rows. The other subgroup elements shift every digit; diagonal conjugation cannot change those shifts, so their single-site traces vanish. Nonidentity diagonal line terms remain unchanged and traceless on each factor. The complementary unitary changes no quintet marginal. This proves protection, not a bound on the remaining cuts.
- **Verified (re-scored, 60-second command):** Incumbent maximum 0.46410161513775494, minimum cut diagnostic 0.4641016151377543. Hence the incumbent cannot itself be in any protected chart. No shared warm start was present; the previous H31 directory was absent, and H33 W states were not authorized inputs. Their fit is unknown; no W endpoint was loaded.
- **Numerical (60-second command, `dry_progress.jsonl`):** 34.125 s import; directional derivative −0.0054646692687 versus −0.0054646692726 finite difference. Protected errors below 2.3e−15 across chart stages. Graph and fitted endpoints scored 0.984398 and 0.903234; the latter released to 0.829981. These abbreviated schedules do not estimate a floor.
- **Numerical (additional 24 s smoke):** All ten graph/line combinations stayed below 1.1e−15 protected error at initialization. Two-iteration SLSQP exercised two active cuts and reached its iteration cap (status 9). Reproduce after defining `$s,$py` above:

```powershell
@'
import sys,pathlib
p=pathlib.Path(sys.argv[1])
sys.argv=[str(p),"60"]
__file__=str(p.resolve())
exec(p.read_text().split("\ntry:\n    main()")[0])
stats.update(current="smoke",best=0.)
for i in range(10):
    rows,v,perm=setup(i,None)
    model=Chart(rows,v)
    print(i,P.cut_errors(model.build(model.x)[0])[protected].max())
    if i==0: polish(model,model.x,deadline)
'@ | & $py -B - $s
```

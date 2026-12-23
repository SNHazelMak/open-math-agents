# Session 1 — dyadic phase search

Plan: construct L3's 34-cut graph trace polynomial from coefficients, not a checkpoint. Add modular phase terms on two parallel affine planes of eight binary site coordinates (then vary the frame, directions, transverse triples and quartics), or all nonconstant Boolean monomials on four global linear parities, retaining at least one cubic or quartic. The parity monomials can have much higher degree when expanded on physical bits. Use orders 8 and 16. Grid the first two cubic coefficients except the graph origin in cycle zero, then anneal by bad rows, breaking ties by engine max_err. Grid completion is logged, not presumed. From both the best row-count and best engine starts, perturb all 65,536 angles and minimize log-sum-exp of squared cut errors via L-BFGS continuation. No amplitude freedom or file warm starts. Each cycle appends cumulative results below. No exclusion outside tested cases is inferred.

From `research\ame84` (PowerShell):

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$d='teams\efa1985e-46f2-4a9d-9287-29317ee99942\dyadic-phase'
& $py -B -X faulthandler "$d\search.py" --seconds 8880
# Dry start instead:
& $py -B -X faulthandler "$d\search.py" --seconds 60 --smoke
```

**Verified (exact reduction).** For graph sign plus table on XOR syndromes, write row and column syndromes as $R a,C b$. For each nonzero row XOR $d$, the graph difference is a binary character of $b$ up to an irrelevant constant. If nonconstant on the kernel of $C$, translation pairs every bin with its antipode. Otherwise the character and the table difference are constant on each equal-sized column fibre. Thus count just one representative per fibre, grouped by $R a$ and $d$. Weight failing rows by row-fibre size, and divide ordered failures by two for unordered pairs. Only the 35 engine orientations are counted. The smoke command checked equality with direct uncompressed histograms for one nonzero coefficient vector in each family/order.

**Verified (exact) / numerical.** Dry run `1798018762339516700`, 124 measurements; independent minima, not necessarily the same vector. First three columns are exact histogram defects; errors are numerical engine scores. The parity families often saturate all 8,960 bad rows, leaving the numerical tie-break important. Trial counts and later random draws depend on timing. See `progress.jsonl` for masks, terms and coefficients (`at`, `rows_at`, `pairs_at`, `cuts_at`).

|Family|Bad cuts|Bad rows|Bad pairs|Discrete max_err|Relaxed max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|31|6720|12672|2.68720934|2.39279357|
|parity-8|35|8960|31168|1.51038075|1.45372965|
|plane-16|31|7040|13440|2.67307298|2.41762874|
|parity-16|34|8704|31424|1.29212919|1.29170700|

**Verified (exact) / numerical.** Production-path grid smoke completed all 63 nonzero plane-8 coefficient pairs. A single unit cubic on the first three selected bits has 22 bad cuts, 4,224 bad rows and 5,184 bad unordered pairs (engine 3.7578345284963754). The undeformed graph has one bad cut, 256 bad rows and 1,920 bad pairs (engine 3.872983346207417). Reproduce both independently of timing:

```powershell
& $py -B -X faulthandler -c "import sys;sys.path.insert(0,r'$d');import search as s;import numpy as np; f=s.make('plane',8,True);print(f.masks); exec('for t in (np.zeros(256,np.int32),f.basis[0]):\n a=f.defects(t); print((a[:,0]>0).sum(),a.sum(0),s.P.metrics(f.roots[(4*s.G+t[f.s])%8].reshape(s.P.shape)))')"
```

### Run 1798018901304131900, through cycle 0 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|1038|22|4096|4864|1.58770152481547|
|continuous-plane-8|399|–|–|–|0.776534826917849|
|parity-8|1073|31|7936|12032|1.19524747375463|
|continuous-parity-8|293|–|–|–|0.673449328897556|
|plane-16|796|19|3456|4416|1.68013240700754|
|continuous-plane-16|354|–|–|–|0.66213655755081|
|parity-16|809|32|8192|12800|1.21999402849859|
|continuous-parity-16|196|–|–|–|0.712504621952625|

### Run 1798018901304131900, through cycle 1 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|1464|22|4096|4864|1.22844510740259|
|continuous-plane-8|762|–|–|–|0.659246793127808|
|parity-8|1384|31|7936|12032|1.19524747375463|
|continuous-parity-8|554|–|–|–|0.670407360759568|
|plane-16|1097|19|3456|4416|1.27129071103591|
|continuous-plane-16|557|–|–|–|0.66213655755081|
|parity-16|1015|32|8192|12800|1.03177303920192|
|continuous-parity-16|357|–|–|–|0.712504621952625|

### Run 1798018901304131900, through cycle 2 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|1663|22|4096|4864|1.22844510740259|
|continuous-plane-8|964|–|–|–|0.659246793127808|
|parity-8|1604|31|7936|12032|1.10497550611803|
|continuous-parity-8|782|–|–|–|0.670407360759568|
|plane-16|1416|19|3456|4416|1.27129071103591|
|continuous-plane-16|1009|–|–|–|0.649272727580756|
|parity-16|1470|32|8192|12800|1.03177303920192|
|continuous-parity-16|806|–|–|–|0.679275527231882|

### Run 1798018901304131900, through cycle 3 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|2072|22|4096|4864|1.22844510740259|
|continuous-plane-8|1374|–|–|–|0.659246793127808|
|parity-8|2083|31|7936|12032|1.10497550611803|
|continuous-parity-8|1159|–|–|–|0.639694823041828|
|plane-16|1805|19|3456|4416|1.27129071103591|
|continuous-plane-16|1493|–|–|–|0.649272727580756|
|parity-16|2070|32|8192|12800|1.03177303920192|
|continuous-parity-16|1426|–|–|–|0.663162407659692|

### Run 1798018901304131900, through cycle 4 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|2613|21|3712|4544|1.22844510740259|
|continuous-plane-8|1980|–|–|–|0.656514186710685|
|parity-8|2558|31|7936|12032|1.10497550611803|
|continuous-parity-8|1821|–|–|–|0.639694823041828|
|plane-16|2464|19|3456|4416|1.27129071103591|
|continuous-plane-16|2146|–|–|–|0.649272727580756|
|parity-16|2765|32|8192|12800|1.03177303920192|
|continuous-parity-16|2102|–|–|–|0.663162407659692|

### Run 1798018901304131900, through cycle 5 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|3266|21|3712|4544|1.22844510740259|
|continuous-plane-8|2285|–|–|–|0.656514186710685|
|parity-8|2775|31|7936|12032|1.10497550611803|
|continuous-parity-8|1982|–|–|–|0.639694823041828|
|plane-16|2656|19|3456|4416|1.27129071103591|
|continuous-plane-16|2343|–|–|–|0.649272727580756|
|parity-16|2892|32|8192|12800|1.03177303920192|
|continuous-parity-16|2339|–|–|–|0.663162407659692|

### Run 1798018901304131900, through cycle 6 (cumulative)

Reproduce with the production command above; use this run's `progress.jsonl` summary for the exact masks and coefficients. Timing affects proposal counts. Columns are independent minima.

|Family|Trials|Verified exact bad cuts|Verified exact bad rows|Verified exact bad pairs|Numerical best engine max_err|
|---|---:|---:|---:|---:|---:|
|plane-8|3416|21|3712|4544|1.22844510740259|
|continuous-plane-8|2438|–|–|–|0.656514186710685|
|parity-8|2775|31|7936|12032|1.10497550611803|
|continuous-parity-8|1982|–|–|–|0.639694823041828|
|plane-16|2656|19|3456|4416|1.27129071103591|
|continuous-plane-16|2343|–|–|–|0.649272727580756|
|parity-16|2892|32|8192|12800|1.03177303920192|
|continuous-parity-16|2339|–|–|–|0.663162407659692|

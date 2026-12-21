# A first-moment separator excludes the old diagonal witness, not the twisted sector

**Computer-assisted exact.** The 671-weight certificate in `84ec098c` is valid for the entire literal $-i$ sector. It excludes the rational `b6f17083` witness, even as the ordinary squared-overlap table of an ensemble of sector states. **It does not exclude all feasible diagonal tables.** A new rational primal, [`extended_primal.json.gz`](extended_primal.json.gz), passes the original tests *and all 131,072 class-0 first-moment bounds simultaneously*, using one common probability vector. **Open:** C3, and hence the twisted $(4,4)$ no-go, is not decided.

## 1. The certificate and its domain

**Proved (reduction to a finite check).** Use cycle-position order $A_0,\ldots,A_3,B_0,\ldots,B_3$, where the physical site lists are $(0,4,2,6)$ and $(1,3,7,5)$. The operator $T$ moves content forward in each four-cycle, then applies $D=\operatorname{diag}(1,1,-1,-1)$ at both destinations numbered zero. Put $V=\ker(T+iI)$. This is the pre-Hadamard physical convention of the reviewed `36426e0b`, `d92ee5fb` and `b6f17083` drafts; no particular ray's symmetry or support is assumed.

The local nibble $t$ has bits $(x_h,x_l,z_h,z_l)$ from least to most significant. Write $P_t=i^{y(t)} X^x Z^z$, with $y(t)=|x\cap z|$, so $P_4=D$. Pair the **cycle positions** in the order $(0,2),(4,6),(1,3),(5,7)$. For $x=(x_0,\ldots,x_3)$, an $L$ label puts $(P_{x_j},P_{x_j})$ on pair $j$; a $G$ label puts $(P_{x_j\oplus4},P_{x_j})$ there. Both are **ordinary**, Hermitian overlap families; $G$ is not a bilinear Bell-shadow readout.

On one pair, $\beta_t=\operatorname{vec}(P_t)/2$ is a normalized Bell vector (row-major vectorization). On the four-pair product basis, one turn takes

$$
(a,b,c,d)\longmapsto(c\oplus4,d\oplus4,a,b).
$$

Indeed the first two pairs move into the last two without reversal. The other two reverse and receive $D$ on their first site, so their matrices become $D P_t^{\mathsf T}$. Define $e(u,v)$ by $P_uP_v=i^{e(u,v)}P_{u\oplus v}$:

$$
e(u,v)=y(u)+y(v)-y(u\oplus v)+2\,z_u\cdot x_v\pmod4.
$$

The reversal phase exponent is therefore $s(t)=2y(t)+e(4,t)$. Along one turn the orbit coefficient exponent increases by $s(c)+s(d)+1$, the last $1$ coming from division by $-i$. Every label cycle has length four: the second turn XORs all four nibbles by $4$. A cycle contributes one normalized $O_k$ (entries $i^{f_j}/2$) precisely when its accumulated exponent is zero modulo four; otherwise it contributes none. The retained $O_k$ are a complete orthonormal basis of $V$.

On $\beta_t$ the pair operator $(P_u,P_v)$ sends $P_t$ to $P_uP_tP_v^{\mathsf T}$ with label $t\oplus u\oplus v$ and phase $i^{e(u,t)+e(u\oplus t,v)+2y(v)}$. Thus an $L$ Pauli fixes every product label; a $G$ Pauli takes it to its **second turn**. Neither ever connects distinct label cycles. It follows that every compression to $V$ of these Paulis is diagonal in the $O_k$ basis. This does **not** require the uncompressed Pauli to preserve $V$. In particular, if $\omega_{xk}=\langle O_k|P_x|O_k\rangle$, every normalized sector density operator has ordinary moments

$$
m_x=\sum_k p_k\omega_{xk},\qquad p_k=\langle O_k|\rho|O_k\rangle\ge0,\quad\sum_k p_k=1.
$$

This is why a check on the basis vectors suffices for arbitrary superpositions and mixtures. No averaging of an unknown state over the search symmetries is needed.

**Computer-assisted exact (spectrum).** [`cert_verify.py`](cert_verify.py) reads the original JSON weights $d'_x$, derives the phases above, regenerates all 16,384 label cycles and retains 8,192. For each of the 671 physical Paulis, it contracts all four orbit entries with the physical bra and ket phases, checking that the imaginary sums vanish. After clearing the common weight denominator, the census for $\sum_xd'_x\omega_{xk}$ is:

| Compressed eigenvalue | Multiplicity |
|---:|---:|
| $-81$ | 128 |
| $-33$ | 72 |
| $-1$ | 7,992 |

Consequently $\sum_x d'_x m_x\le-1$ for every sector state. The checker uses only integer arrays with checked accumulation bounds and Python rational/integer arithmetic; it does not read the floating witness, saved orbit arrays, LP output or any pickle. In `84ec098c`, `first_moment_lp.py`, `farkas_sym.py`, `symmetrize_cert.py` and `make_cert_json.py` explain how the weights were **found**, not why they are valid.

## 2. What is excluded, and what AME actually forces

**Proved.** For a pure state write $r_x=\langle\psi|P_x|\psi\rangle$ and $a_x=r_x^2$. For an ensemble of normalized sector vectors let $m_x=\mathbb E r_x$ and $a_x=\mathbb E r_x^2$. Then $m_x^2\le a_x$ by Cauchy–Schwarz (equality for a single vector). More generally $a_x$ may be an upper bound on the squared first moment. The spectrum gives the necessary box test

$$
1\le-\sum_x d'_x m_x\le\sum_x |d'_x|\sqrt{a_x}.
$$

Thus **any** nonnegative table with right-hand side strictly below one on the certificate support is impossible; the other coordinates, the Bell-shadow table, and the LP symmetry ansatz are immaterial.

For an AME vector the expectation of any nonidentity Pauli of ququart weight at most four vanishes, by taking its trace against a maximally mixed four-party marginal. Also $T^4=P_g$ for $g=(4,\ldots,4)$ and $P_g=+I$ **on $V$**. Multiplying a commuting Pauli by $P_g$ therefore preserves its expectation up to the canonical Pauli sign. All $L$ labels commute with $g$ (each local commutator occurs twice). Among the 95 certificate $L$ labels, 14 have minimum of the original and $g$-translated weights equal to two, and 81 have minimum four. **All 95 zeros are necessary for AME**, not extra zeros imposed by the old witness.

In contrast the 576 certificate $G$ labels have minimum translated weight six (144 labels) or seven (432). Their $d'_x$ are positive and total 324. For AME in $V$, or a sector ensemble with the 95 zero entries, one necessarily has

$$
\sum_{x\in G}d'_x m_x\le-1,\qquad
\sum_{x\in G}d'_x a_x\ge 1/324,\qquad
\max_{x\in G} a_x\ge 1/104976.
$$

Here $G$ in the sums means **only the 576 used labels**. The second inequality follows by weighted Cauchy–Schwarz, and $104976=324^2$. In particular, AME does **not** justify imposing the old small upper bound at every such label.

**Computer-assisted exact (old witness).** Decoding the per-label entries directly from `b6f17083/primal.json.gz`, using the audited integer histogram layout, gives:

| Support | Count | $\sum \lvert d'_x\rvert$ | Old $a_x$ (per label) |
|---|---:|---:|---:|
| $L$ | 95 | 167 | $0$ |
| $G$ | 576 | 324 | $81747/50000000000$ |

The square of the old box cost is exactly $324^2(81747/50000000000)=536342067/3125000000<1$. This excludes that table even as an ensemble of sector vectors **not individually assumed AME**, if its stated zeros and bounds must be matched. It also excludes all tables bounded above by it on those 671 labels. The referee separately checked that `witness_class0_float.npz` contains the same ordinary tables rounded by the exporter and that even its stored binary values, treated as exact dyadic bounds, satisfy the strict box-cost test. It does not contradict the prior exact feasibility of the *unlifted* LP: that program never required common sector first moments. I replayed its original integer verifier, including the translated Cauchy checks; it passed.

## 3. Other interrupted experiments: numerical evidence only

All targets below are the **old** witness's class-0 tables. A readout SSE is a sum of squared table-entry residuals, not an AME cut defect. [`numerical_replay.py`](numerical_replay.py) scores the saved factors and AP and V-only checkpoints without optimizing or regenerating any large cache.

| Experiment | Observation | Scope |
|---|---|---|
| `bm_mix` | Rank 2 checkpoint: four-table SSE $0.0629473$. Rank 16: $9.70193\cdot10^{-5}$ after 4,000 iterations. The separate `r16_a` log ends after the gradient check. | Columns are genuine sector amplitudes with mixture weights absorbed into scale; exact identity readout would normalize the mixture. No exact fit. Section 2, **not** the optimizer, excludes an exact genuine mixture. |
| `bm_diag` | Ranks $(16,16)$, 3,000 iterations: SSE $5.61173\cdot10^{-9}$; diagonal-difference SSE after summing into 24 orbits $3.12315\cdot10^{-15}$. | Independent real/complex PSD factors, not probabilities and their squares. This version only penalizes grouped diagonal mismatch; its pointwise DNN, off-diagonal coupling, and individual-diagonal violations have combined SSE $1.7050\cdot10^{-8}$. |
| `bm_relax` | Replayed $(16,16)$ checkpoint (no terminal log in the directory): readout SSE $9.77707\cdot10^{-5}$; total unweighted constraint-penalty SSE $9.36974\cdot10^{-12}$. | Penalizes negative entries of the ordinary moment matrix, $\lvert U_{kl}\rvert>V_{kl}$ off diagonal, and unequal diagonals. Small penalties do not imply simultaneous feasibility; no iteration count or solver exit is inferred from this file. |
| `ap_v.log` | Dykstra iterate gap $168.2$ at iteration 0, $21.21$ at 3,999; still decreasing. Replayed endpoint gap $21.2109194$; saved $Q$ is entrywise nonnegative with class-sum residual at most $3.6\cdot10^{-12}$. | Ordinary moment block only: PSD versus entrywise nonnegativity plus target class sums, in the script's weighted norm. The nonnegative affine projection uses a capped numerical inner solve; neither a positive limiting distance nor a separating matrix was certified. |
| `kelley_v.log` | Outer-LP $t^*$ rose from its artificial floor $-1000$ to $-0.6330755$ at iteration 10; the candidate's worst block eigenvalue was about $-6407$. The log counts 1,203 cuts including 97 just generated. | The rise toward zero may suggest feasibility of the weaker relaxation, but is equally compatible with later separation. No PSD-feasible iterate, positive verified lower bound, or exact dual. |
| `sdp_class0` | SCS uses class-sum readouts and a common PSD shift; modes include V-only and two-block runs with or without the off-diagonal coupling (both retain diagonal equality). The saved **V-only** point has $t=1.77415$, minimum entry $-0.04873$, and minimum *shifted* block eigenvalue $-19.0972$. | It is not even feasible at its stored shift. A primal iterate's positive $t$ is not an optimum lower bound. No conclusion about infeasibility or the full coupled SDP; no new SDP solve. |
| `control_genuine` | Replayed the existing seed-5 normalized sector vector with its **own** target, using the existing blocks. Relative class-readout errors $\le6.7\cdot10^{-16}$; minimum ordinary entry $7.61\cdot10^{-9}$; $\max(\lvert U\rvert-V)\approx1.32\cdot10^{-23}$; minimum block eigenvalues about $-3.41\cdot10^{-19}$ and $-5.96\cdot10^{-21}$. | Positive control for signs, contractions and blocks, consistent with floating roundoff. Not an AME control and not a solution for the witness target. |

The spectral proof concerns literal individually indexed Paulis. It does not rely on an identification between their entries and a program's grouped class-sum constraints.

## 4. Retesting with the diagonal table free

**Proved (which extension).** Keep the `b6f17083` constraints on the ordinary and bilinear squared tables $a,b$. Add one probability distribution on **all** the Bell-orbit states, and require

$$
p_k\ge0,\quad\sum_k p_k=1,\qquad
\left(\sum_k p_k\omega_{xk}\right)^2\le a_x
\quad (x\text{ in either complete }L,G\text{ family}).
$$

These are necessary for a genuine AME state, by §§1–2. Jointly the last inequalities are convex quadratic boxes, not one finite linear program as written. Equivalently impose $a_x\ge2s\sum_kp_k\omega_{xk}-s^2$ for all rational $s$; for fixed $p$ each is simply a rational lower bound on $a_x$. For the ordinary first moments alone every $p$ in the simplex is even realizable by a sector vector $\sum_k\sqrt{p_k}O_k$ **on these two families**. The inequality lift does not require that vector's *squares* or its bilinear data equal the supplied tables.

**Computer-assisted exact (positive answer to feasibility).** `extended_primal.json.gz` contains 1,175 ordinary numerators in the `b6f17083` layout (denominator $19110297600000000000$) and **all 8,192** orbit masses in least-Bell-label order (denominator $2985984$; 7,492 positive). The bilinear table is the derived signed Fourier transform, not freely adjusted. [`check_extension.py`](check_extension.py):

1. Reconstructs local pair cells and signed zero classes from `b6f17083`'s integer routines. On the full ordered four-pair type grid it checks the ordinary self-transform, Bell transform with nonnegative capped outputs, anchors, zero and translation rules, weights, all 256 subset shadows, and the old ordinary/bilinear translated mass and Cauchy tests ($256$ and $65,536$ bins for $T,T^2$). The small $1/33$ caps are extra checks on this candidate, not universal AME constraints. The input histograms define a candidate for all physical labels, **not** a lossless reduction asserted for arbitrary states.
2. Checks exact normalization and derives the Bell-orbit phases independently of the discovery readouts. For each family it contracts the four physical $16\times16$ pair kernels in Gaussian-integer arithmetic. Every imaginary part vanishes. It checks each of the $2\cdot16^4$ squared bounds by integer cross multiplication; 3,458 first moments in $L$ and 31,472 in $G$ are nonzero.
3. On the 576 separating $G$ labels the new first moments are **all exactly $-1/324$**. Their new $a_x$ are $279023/25000000000$ (432 entries) and $49146369/20000000000$ (144 entries), both above $1/324^2$. This shows exactly how the old contradiction is avoided.

[`find_extension.py`](find_extension.py) used two numerical LPs for discovery: choose orbit masses with the old zeros, then hold those rational masses fixed and solve for a different diagonal table with the resulting lower bounds. The 24-way grouping for the masses and the pair-histogram ansatz for the table were **primal construction shortcuts only**. Rounded free coordinates were lifted by rational linear solves. Only the exact verifier is needed to establish feasibility. Since there is a feasible point even for the full box system just specified, no valid Farkas combination of its linear inequalities can exclude all the old LP's feasible points.

**Open (a concrete gap).** The extension neither equates $a_x$ with a common pure state's squared moments nor supplies coherent off-diagonal or bilinear amplitudes. For example, take the *particular diagonal mixture* $\rho_p=\sum p_k|O_k\rangle\langle O_k|$ of our extension. Its ordinary expectation at the cycle-position label $(0,4,0,0,0,5,0,1)$ is exactly **$-1/4608$**, although its assigned $a_x$ is zero and AME requires this weight-three expectation to vanish. This label is outside both families. The calculation does **not** exclude other coherences with the same $p$: outside class 0, dropping them is not justified. A stronger test must relate more coordinates or higher moments of the *same* state. No shell is covered and no unrestricted or sector AME state is constructed or ruled out.

## Replay and provenance

Run in this directory (PowerShell; do not use Python `-O`):

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS='1'; $env:OMP_NUM_THREADS='1'
& $py -B .\cert_verify.py
& $py -B .\check_extension.py
& $py -B .\referee_first_moment.py
# Optional numerical checkpoint scoring, and rediscovery without overwriting the shipped primal:
& $py -B .\numerical_replay.py
& $py -B .\find_extension.py
# Optional archived positive control (only reads existing caches):
Push-Location '..\84ec098c-3f1c-47ee-aa57-9c0af6386df9'
try { & $py -B .\control_genuine.py } finally { Pop-Location }
```

The exact checkers need Python and NumPy (integer arrays only), not SciPy, CVXPY, an SDP solver, or the large pickles. The `.out` files here record the two exact replays, the two-LP search and the numerical checkpoint/control replays. A fresh search reproduced the shipped compressed primal byte-for-byte (SHA-256 `452981e34440d2c36653a2524595e260aca44a920d5741d9a0431be52d930cf6`). `kernels.npz` was not needed.

Local context: [board prior-work survey](../../prior_work_board.md), [saved brief](../../board_prior_notes_2026-12-10.txt), [project findings](../../findings.md), [literal C3 plan](../../qed/l3-certified-53689d8c/plan.md), [previous diagonal draft](../b6f17083-ae42-422e-b3c8-af4a8d101049/draft_1.md) and [its review](../b6f17083-ae42-422e-b3c8-af4a8d101049/review_1.md). Prior notes provided context, not premises for either exact certificate.

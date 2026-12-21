# C3 (round 1, claudeopus55): not proved — literal witnesses, a character-sensitive block lemma, and matched-control screening

**STATUS: C3 is NOT proved. No counterexample was found: no AME(8,4) vector and no common zero of $I_0$, so no `counterexample_*.npy` is saved.** I found no Gröbner, Positivstellensatz/SOS, interval or structural certificate for the full C1/C2 system or for any subsystem. This file gives exact preparatory results, a proved degree-two barrier, and numerical screening. The screening is calibrated against exactly feasible controls but does not decide anything. The final section states the exact remaining system.

| § | Result | Label |
|---|---|---|
| 1 | Degree-two (one-copy) Stengle certificates cannot refute the full system, hence cannot refute any subsystem, in the $U$ presentation. | proved, using the computer-assisted exact witness of the plan's survey |
| 2 | All twelve graph witnesses of `L3/transport_verify_r1.py` are realised as points of the **literal** flat slice $\mathcal U_{-i}$. Each satisfies all but its one or two failing orbits. | computer-assisted exact (twist identity); numerical (the float arrays) |
| 3 | $T^2=D_0D_4D_1D_3\circ\Pi^2$. The eight $\Pi^2$-side-exchanging cuts form the four extra orbits, labelled by $\delta\in\mathbb Z/4$. $I_0$ uses $\delta\in\{0,2\}$, $I_1$ uses $\{1,3\}$, and the four exactly feasible ten-sets are precisely the *adjacent* pairs. | computer-assisted exact |
| 4 | Lemma 2: on a flat side-exchanging cut the (signed) flattening is block diagonal, with an **antisymmetric** $128\times128$ unitary block and a **symmetric** one. For $\mu=\pm1$ the roles are exchanged. Corollary: $I_0$ contains a twisted AME(4,16) on consecutive site pairs. | proved; numerical consistency check on all witnesses |
| 5 | Matched-control screening from the literal witnesses. Feasible ten-orbit controls reach exact zeros from 4 of 28 distinct (start, control) pairs. $I_0$ and $I_1$ reach no zero in 14. Random starts plateau identically for candidate and control. | numerical (weak evidence, not proof) |

Conventions are those of `../plan.md`, `../../twisted-44-nogo-96644ba6/plan.md` (L1–L2) and `cutsubset_opt_claudeopus55_r1.py` of that L3 folder. $\psi$ is a $(4,)^{8}$ tensor with axis $j$ = physical site $j$. $T=D_0D_1\Pi$ with $\Pi:0\to4\to2\to6\to0,\ 1\to3\to7\to5\to1$, and $D=\operatorname{diag}(1,1,-1,-1)$ acts at the destination sites $0,1$. The halves are $A=(0,4,2,6)$ and $B=(1,3,7,5)$, read as positions $0..3$, and $U=16F_A(\psi)$. Also $E=\{0123,0124,0126,0127,0135,0147,0235,0236\}$, $I_0=E\cup\{0134,0367\}$ and $I_1=E\cup\{0136,0145\}$.

---

## 1. Degree-two certificates cannot exist (proved)

Use the C2 "solver use" presentation. The real unknowns are the real and imaginary parts of $u=\operatorname{vec}U$, and the constraints are:

- the real-linear twist equations $RUR^{-1}+iU=0$;
- the real components of $U^\dagger U-I$ and $UU^\dagger-I$;
- the quadratic $q_w(U)=\operatorname{tr}(U^\dagger PUQ^{\mathsf T})$ for all $w\in W$ (or any subset).

**Proposition 1.** There is no identity
$$-1=\sum_j a_jf_j+\sigma_0,$$
where the $f_j$ are these constraints, the multipliers $a_j$ have degree $\le 2-\deg f_j$, and $\sigma_0$ is a sum of squares of polynomials of degree $\le1$.

*Proof.*

1. **Witness.** Let $\rho=P_W/4$ be the rank-four mixed state of `../../twisted-44-nogo-96644ba6/plan.md`, survey bullet 4, checked exactly by `survey_checks.py` there. Its support lies in $V=\ker(T+iI)$, and every four-site marginal equals $I/256$.
2. **Functional.** Write $\rho=\sum_k p_k\psi_k\psi_k^\dagger$ with $\psi_k\in V$, and put $U_k=16F_A(\psi_k)$. Draw $k$ with probability $p_k$, multiply by an independent uniform global phase, and let $L$ be the resulting expectation on polynomials of degree $\le2$ in $(\operatorname{Re}u,\operatorname{Im}u)$.
3. **Signs.** Then $L(1)=1$, $L(\sigma_0)\ge0$, and $L$ of every linear polynomial is $0$ (phase average).
4. **Linear constraints.** A twist equation times a linear multiplier has $L=0$, because each $U_k$ satisfies the twist exactly.
5. **Quadratic constraints.**
   - $L\big((U^\dagger U-I)_{ab}\big)=256\,(\rho_B)^{\mathsf T}_{ab}-\delta_{ab}=0$, since $B=1357$ is a four-set. Likewise $UU^\dagger-I$ with $A=0246$.
   - $L(q_w)=256\operatorname{tr}(\rho\,P\otimes Q)=0$, since $P\otimes Q$ is a nonidentity Pauli supported in a four-set.
6. **Contradiction.** Applying $L$ to the identity gives $-1\ge0$. $\square$

So any certificate in these coordinates needs degree at least four (two-copy data). This restates the plan's "one-copy affine PSD is insufficient" as a statement about certificates. It says nothing about the C1 lifted $(H,V)$ coordinates with the shell, where no analogous functional is exhibited here.

---

## 2. Literal-sector graph witnesses (`witnesses_claudeopus55_r1.py`, `.out`, `.npz`)

The witnesses of `L3/transport_verify_r1.py` are graph vectors $\phi(x)=(-1)^{q(x)+v\cdot x}$. They are eigenvectors of a **local Pauli conjugate** $T'=(P_A)_0(P_B)_1\Pi$ of $T$, not of $T$ itself. The script does three things.

1. **Rebuild.** It rebuilds $\phi$ from the archived bits, using the $v$ that `twist(rows,q,3)` returns for the character $i^3=-i$.
2. **Exact twist search.** It searches all signed Hermitian two-qubit Paulis $(P_A,P_B)$ and verifies $(P_A)_0(P_B)_1\Pi\phi=-i\phi$ by comparing integer arrays. This step is **computer-assisted exact**.
3. **Rotation to the literal sector.** Each $P_X$ is Hermitian with spectrum $(1,1,-1,-1)$, so some unitary $K_X$ has $K_XP_XK_X^\dagger=D$. The product $K_A^{\otimes4}\otimes K_B^{\otimes4}$ is on-site, the same on every site of a half, so it commutes with $\Pi$. It maps $T'$ to $T$ and preserves every cut spectrum. Hence $\psi=K\phi\in\ker(T+iI)$ has exactly the cut errors of $\phi$.
   - Existence of such $K$ is exact.
   - The stored $K$ comes from `eigh`, so the arrays are **numerical**: $\|T\psi+i\psi\|\le7\times10^{-17}$, block unitarity error $\le7\times10^{-15}$.

**Outputs.** All twelve rotated witnesses are flat on $0246$ ($e^2\le2\times10^{-31}$). Each has nonflat set exactly its recorded failure set:

- $e^2=3$ on each failing orbit, except $e^2=15$ for $0127$ and $0235$;
- the eight singleton witnesses fail one member of $E$;
- the four pair witnesses fail $\{0134,0145\}$, $\{0145,0367\}$, $\{0134,0136\}$ or $\{0136,0367\}$.

These are the first calibration points for $I_0$-type systems inside the literal block parametrisation $U=\sum_jQ_{j+6}W_jQ_j^\dagger$ of `c3_common_claudeopus55_r1.py`. That parametrisation is checked in `validate_claudeopus55_r1.out`:

- $T\leftrightarrow R\,U\,R^{\mathsf T}$;
- random blocks give $T\psi=-i\psi$;
- the chart witnesses $W_1,W_2$ of the L3 folder reproduce their nonflat sets;
- finite-difference gradients agree.

---

## 3. The extra orbits are indexed by $\delta=b-a$ (computer-assisted exact; `structure_claudeopus55_r1.py`, `.out`)

1. **$T^2$.** $T^2=D_0D_4D_1D_3\circ\Pi^2$, where $\Pi^2=(0\,2)(4\,6)(1\,7)(3\,5)$. By hand: $R^2=D_0PD_0P=D_0(PD_0P^{-1})P^2=D_{\mathrm{pos}0}D_{\mathrm{pos}1}P^2$ on each half, and positions $0,1$ are the sites $0,4$ and $1,3$. The script checks this on an integer vector with all coordinates generic.
2. **Side-exchanging cuts.** The balanced cuts with $\Pi^2(S)=S^c$ are exactly the eight cuts $S=A\{a,a+1\}\cup B\{b,b+1\}$ (positions mod 4). $\Pi$ sends $(a,b)\mapsto(a+1,b+1)$, and complementation sends it to $(a+2,b+2)$. So $\delta=b-a$ labels the four $\Pi$-orbits:
   $$0134:\delta=0,\quad 0136:\delta=1,\quad 0367:\delta=2,\quad 0145:\delta=3 .$$
   The independent half shift $S$ of C2 acts by $\delta\mapsto\delta-1$, and the reflection $F$ by $\delta\mapsto-\delta$. This matches "$S$ exchanges $I_0,I_1$; $F$ preserves each".
3. **Feasibility pattern.** $I_0$'s extras are the **opposite** pair $\{0,2\}$ and $I_1$'s are $\{1,3\}$. The four pair witnesses show that $E\cup\{\delta,\delta+1\}$ is exactly feasible for every $\delta$ (adjacent pairs). The singleton witnesses show that all four extras together with $E\setminus\{c\}$ are feasible for every $c\in E$.

Consequently any infeasible subsystem must use all of $E$, which is the plan's hitting-set statement. It must also use two **opposite** side-exchanging orbits. Opposite orbits with $E$ minus one cut, or adjacent orbits with all of $E$, are exactly feasible.

---

## 4. Lemma 2: antisymmetric/symmetric blocks on side-exchanging cuts (proved)

**Lemma 2.** Let $\mu^4=1$ and $T\psi=\mu\psi$. Let $S$ be one of the eight side-exchanging cuts, ordered $(s_1,\dots,s_4)$, and order $S^c$ as $(\Pi^2s_1,\dots,\Pi^2s_4)$. Suppose $\psi$ is flat on $S$ and let $M=16F_S(\psi/\|\psi\|)$, which is unitary. Put:

- $K=D^{\otimes4}$ (diagonal, $\pm1$ by high-bit parity, trace $0$);
- $J_2$ the diagonal sign $\prod\{D_k:\Pi^2s_k\in\{0,4,1,3\}\}$ in the column variables;
- $Y=MJ_2$.

Then $Y$ commutes with $K$, so $Y=Y_+\oplus Y_-$ with $128\times128$ unitary blocks, and
$$Y_+^{\mathsf T}=\mu^2Y_+,\qquad Y_-^{\mathsf T}=-\mu^2Y_- .$$
For $\mu=\pm i$, the even block is an antisymmetric unitary and the odd block a symmetric unitary. For $\mu=\pm1$ it is the reverse.

*Proof.*

1. **Transpose rule.** With this ordering, $\Pi^2$ moves the digit of $s_k$ to $\Pi^2s_k$ and back. So it transposes the coefficient matrix: $\Pi^2\operatorname{vec}M=\operatorname{vec}M^{\mathsf T}$.
2. **The eigen-equation.** $T^2=L\Pi^2$ with $L=D$ on $\{0,4,1,3\}$ (§3). Write $J_1$ for the part of $L$ on rows and $J_2$ for the part on columns, both diagonal signs. Then $T^2\psi=\mu^2\psi$ reads $J_1M^{\mathsf T}J_2=\mu^2M$.
3. **$K=J_1J_2$.** Each pair $\{p,p+2\}$ of positions contains exactly one of positions $0,1$. Hence, after identifying column $k$ with row $k$, $J_1J_2=K$.
4. **Commutation.** Transposing gives $M^{\mathsf T}=\mu^2J_2MJ_1$ (use $\mu^2=\pm1$). Substituting back gives $KMK=M$. As $J_2$ is diagonal, $Y$ also commutes with $K$.
5. **Symmetry.** $Y^{\mathsf T}=J_2M^{\mathsf T}=\mu^2MJ_1$. Hence $KY^{\mathsf T}=\mu^2MKJ_1=\mu^2MJ_2=\mu^2Y$. Restrict to the $\pm1$ eigenspaces of $K$. $\square$

**Check (numerical).** `structure_claudeopus55_r1.out` confirms the block structure on every flat side-exchanging cut of all twelve literal witnesses (residuals $<2\times10^{-15}$). This also independently confirms the orderings and signs.

**Corollary (proved).** Group the sites into the consecutive pairs $\alpha=\{0,4\}$, $\alpha'=\{2,6\}$, $\beta=\{1,3\}$, $\beta'=\{7,5\}$. The cuts $0246$, $0134$ ($\delta=0$) and $0457$ ($\delta=2$, in the orbit of $0367$) are the three $2|2$ splits of these four 16-level parties. A solution of $I_0$ therefore contains:

- an AME(4,16) state, i.e. a 2-unitary $U$;
- with $\Lambda=(D\otimes D)_\alpha(D\otimes D)_\beta\,\mathrm{SWAP}_{\alpha\alpha'}\mathrm{SWAP}_{\beta\beta'}$ and $\Lambda\psi=-\psi$;
- whose two side-exchanging flattenings have the antisymmetric/symmetric block form of Lemma 2.

By §3 that coarse structure is feasible on its own (singleton witnesses). The eight $E$ cuts, which split the pairs, must be added for any contradiction.

The lemma uses the character through $\mu^2$, so it separates $\{\pm i\}$ from $\{\pm1\}$ but not $i$ from $-i$. That is all a proof needs, since L1 identifies $i$ and $-i$ by complex conjugation.

---

## 5. Numerical screening (numerical; weak evidence only)

**Method.** `screen_claudeopus55_r1.py` and `witness_screen_claudeopus55_r1.py` minimise
$$F_I=\sum_{C\in I}e_C^2,\qquad e_C^2=\|MM^\dagger-I\|_F^2/256,$$
over $U(32)^8$ in the exact block parametrisation, so the twist and $0246$ are exact.

- **Optimiser:** L-BFGS in Cayley charts recentred every 300 (or 100) iterations, stopping when the value no longer decreases. Termination is at the relative-reduction tolerance, with Riemannian gradient norm about $10^{-8}$ at the endpoint (`stationary_claudeopus55_r1.py`, `.out`: $1.6\times10^{-8}$ for $I_0$ at $2.4875$ and $1.1\times10^{-8}$ for a control at $2.6437$). These are stationary points, not iteration caps.
- **Starts:** each literal witness, perturbed blockwise by $\exp(0.05X)$ with $X$ a random skew-Hermitian matrix.
- **Objectives:** every ten-orbit set that the start fails on exactly one orbit, namely $I_0$, $I_1$ and the feasible adjacent-pair controls.

**Results** (`witness_screen_*_claudeopus55_r1.out`; terminal $F$; "0" means $F<10^{-17}$, an exact zero to rounding):

| start (fails) | $I_0$ | $I_1$ | $E{+}0136{+}0367$ | $E{+}0134{+}0136$ | $E{+}0145{+}0367$ | $E{+}0134{+}0145$ |
|---|---|---|---|---|---|---|
| 0123 (seed 0 / 1) | 2.833 / 2.833 | 2.904 / 2.904 | 2.867 / 2.904 | **0** / 2.000 | 2.910 / 2.910 | 2.870 / 2.870 |
| 0124 (seeds 0,1) | 2.750 | 2.971 | 2.891 | **0**, **0** | 2.976 | 2.750 |
| 0126 (seeds 0,1) | 2.750 | 2.971 | 2.976 | 2.750 | 2.870 | 1.988 |
| 0135 | 2.971 | 2.750 | 2.891 | 2.976 | **0** | 2.750 |
| 0147 | 2.861 | 2.904 | 2.910 | 2.918 | 2.867 | **0** |
| 0236 | 2.975 | 2.914 | 2.976 | 2.884 | 2.945 | 1.988 |
| 0127 (stopped early) | 5.507 | 5.518 | 5.512 | 5.518 | — | — |
| pair witnesses (4 starts) | 2.488 or 2.583 | 2.583 or 2.488 | 2.644–2.655 | 2.644–2.655 | 2.644–2.655 | 2.644–2.655 |
| Haar random (`screen_*.out`) | 5.530 | — | — | 5.540 | — | — |

**Reading.**

- Among the 7 distinct singleton starts, the feasible controls reach an exact zero for 4 of the 28 (start, control) pairs. In each case the limit is a witness-like point failing the complementary opposite pair with $e^2=3$, e.g. $0145{,}0367$ after starting from the $0123$ witness.
- $I_0$ and $I_1$ never reach zero in the 14 corresponding pairs. Their stationary values are mirror images under the shift $S$ (e.g. $2.750\leftrightarrow2.971$), as §3 predicts.
- If the candidates behaved like a typical control, the chance of no zero in 14 tries would be about $(6/7)^{14}\approx0.12$. Seeds of the same start are strongly correlated, so even this is optimistic.
- From random or $0127$ starts, candidate and control plateau at the same level ($\approx5.5$), consistent with the round-1 calibration that plateaus are not evidence.

**Conclusion: weak numerical evidence that $I_0$ is infeasible, and no evidence against it.** It is not a proof, and the positive floors are only local stationary values.

---

## 6. What remains (exact statement)

C3 is still open. The remaining system is the one in `../plan.md`, C3: $q_w(V)=0$ for all 299,140 labels; $V(I-iH)=I+iH$; the 8,177-variable rational gauge; $3840/17\le\operatorname{tr}H^2\le65280$; optionally $b_g\ge0$ for $g\in G$. Any subsystem suffices.

§§1–4 narrow which subsystems and certificate types can work:

1. In the $U$ presentation a certificate needs degree $\ge4$ (Proposition 1).
2. The constraint set must contain all of $E$ and two opposite side-exchanging orbits ($\delta,\delta+2$). The cheapest candidates are still exactly $I_0$ and $I_1$, which are isomorphic.
3. A proof can use the antisymmetric/symmetric splitting of Lemma 2 on both opposite cuts. Pfaffians of the antisymmetric blocks give extra polynomial invariants, but I did not find an identity relating them to the $E$ cuts.
4. Natural next attempt: a two-copy (degree-4) moment relaxation of $I_0$ in the coarse 16-level picture of §4, symmetrised by $G_{I_0}$ as allowed in C2. Exactly verified rounding would be required, and the literal witnesses of §2 should serve as feasible controls.

No such SDP was run here.

## Files and replay (this folder)

| script | output | content | label |
|---|---|---|---|
| `c3_common_claudeopus55_r1.py` | — | literal $T$, $R$, spectral blocks, cut errors, Cayley chart | helper |
| `validate_claudeopus55_r1.py` | `.out` | conventions, chart witnesses, gradient | exact twist checks on Gaussian integers; rest numerical |
| `witnesses_claudeopus55_r1.py` | `.out`, `.npz` | §2 | exact twist identities; numerical arrays |
| `structure_claudeopus55_r1.py` | `.out` | §§3–4 | exact (1)–(2); numerical (3) |
| `screen_claudeopus55_r1.py` | `screen_claudeopus55_r1.out` | random starts | numerical |
| `stationary_claudeopus55_r1.py` | `.out` | endpoint gradient norms, §5 | numerical |
| — | `zero_<control>_<start>_<seed>_claudeopus55_r1.npy` | blocks $(8,32,32)$ of the five control zeros of §5 (feasible ten-sets only; **not** $I_0$ zeros, not AME) | numerical |
| `witness_screen_claudeopus55_r1.py` | `witness_screen_0134+0145_eps0.05_*.out`, `witness_screen_0123_eps0.05_*.out`, `witness_screen_all_eps0.05_*.out` | §5 | numerical |

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\validate_claudeopus55_r1.py
& $py -B .\witnesses_claudeopus55_r1.py
& $py -B .\structure_claudeopus55_r1.py
& $py -B .\screen_claudeopus55_r1.py "I0,E+0134+0136" 0 1 3 100
& $py -B .\witness_screen_claudeopus55_r1.py 0123 0.05 0 1 6 300   # etc., see .out headers
```

Packages: NumPy, SciPy. No SDP solver was used.

**References.** G. Stengle, "A Nullstellensatz and a Positivstellensatz in semialgebraic geometry", *Math. Ann.* **207** (1974) 87–97 (certificate format, §1). The witness data come from `../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py` (reviewed in `review_gpt62astra_r1.md` there). The rank-four mixed state is from `../../twisted-44-nogo-96644ba6/survey_checks.py`.

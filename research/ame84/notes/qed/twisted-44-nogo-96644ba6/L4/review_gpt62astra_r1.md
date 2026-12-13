# Review of `L4/proof_gpt62astra_r1.md` (independent verifier, r1)

**Verdict: accept.** The proof establishes L4 exactly as stated, for every eigenvalue $\mu$ with $\mu^8=1$, including the target $V=\ker(T+iI)$. It needs no hypotheses beyond L1's equal block dimensions, and I re-derived and checked those independently. The lemma is only a transfer result: it gives **no** positive margin for any sector, because L3 is still open.

## What was checked

**Statement match.** The target is: every unit $\psi$ in a sector has a cycle-flat unit $\phi$ in the same sector with $\|\psi-\phi\|_2\le e_A(\psi)$ and $\max_Ce_C(\phi)\le33\max_Ce_C(\psi)$; hence a flat-slice margin $\delta$ gives $\delta/33$. The proof gives the stronger per-cut bound $e_C(\phi)\le e_C(\psi)+32e_A(\psi)$ for all 35 cuts. Combined with $e_A\le E$, this yields the target exactly. Its "cycle-flat" condition $\rho_A(\phi)=I/256$ is the one used in `plan.md` L2.

**Step-by-step (proved, re-derived by hand).**

1. *Block rule (from L1).* $T=R\otimes R$ with $R$ real orthogonal, so $T\psi=\mu\psi\iff RX=\mu XR\iff XH_j\subseteq H_{j+m}$ for all $j$. Both directions hold: the converse follows by checking on each $H_j$ and spanning. The $H_j$ are mutually orthogonal, as eigenspaces of a unitary.
2. *Polar replacement.* Because $\dim H_j=32$ for all $j$, each block $X_j:H_j\to H_{j+m}$ is square. A full SVD, with the stated completion for zero singular values, gives a unitary $L_jR_j^\dagger:H_j\to H_{j+m}$. Since $j\mapsto j+m$ is a bijection of $\mathbb Z/8$, the orthogonal sum $U$ is unitary on $\mathbb C^{256}$ and obeys the block rule. So $\phi=F_A^{-1}(U/16)\in V_\mu$, $\|\phi\|=1$, and $\rho_A(\phi)=I/256$.
3. *Distance bound.* $X-U$ and $XX^\dagger-I$ are block-diagonal with respect to the orthogonal decompositions. Their blocks are $L_j(\Sigma_j-I)R_j^\dagger$ and $L_j(\Sigma_j^2-I)L_j^\dagger$; the latter holds because $X^\dagger$ maps $H_{j+m}$ into $H_j$. Hence the Frobenius identities are correct. Since $|\sigma-1|\le|\sigma-1|(\sigma+1)$, the inequality holds termwise. The normalizations are also correct: $\|\psi-\phi\|^2=\|X-U\|_F^2/256$ and $e_A(\psi)^2=(16/256)^2\|XX^\dagger-I\|_F^2=\|XX^\dagger-I\|_F^2/256$.
4. *Cut perturbation.* The identity $MM^\dagger-NN^\dagger=(M-N)M^\dagger+N(M-N)^\dagger$ is correct. $\|KZ\|_F\le\|K\|_{\rm op}\|Z\|_F$ and its right-factor variant are standard. Both operator norms are $\le$ the corresponding Frobenius norms, which equal 1. This gives $\le2\|\psi-\phi\|$; multiplying by 16 and using the reverse triangle inequality gives the constant 32. The bound applies to *every* 4-subset with the same $\phi$; complements are not even needed.
5. *Consequence.* $E(\phi)\le E(\psi)+32e_A(\psi)\le33E(\psi)$, so $E(\psi)\ge\delta/33$ whenever $E\ge\delta$ on the flat slice. The parenthetical reduction to L2's mixed-cut representatives is valid. Three facts support it: errors are constant on $\pi$-orbits of cuts for $T$-eigenvectors, because the twist gates are local; $e_A(\phi)=0$; and the 13-orbit list is correct (re-run below). This remark is not part of the lemma.

**Attempts to falsify.** I looked for these problems and found none:

- a hidden need for invertible blocks (zero blocks are handled by the completion);
- a dependence on the $P_\pi$ convention;
- an off-by-16 normalization;
- reliance on cut orbits in the main inequality;
- a $\mu$-specific step (none: the argument is uniform in $m$).

## Computations re-run

- `../survey_checks.py` (cited by `plan.md` for the L2 orbit list): re-run, and the output matches `../survey_checks.out` exactly. There are 13 orbits with sizes $3\times1,4\times2,6\times4$, and the mixed-witness check passes. **Computer-assisted exact.**
- New script `verify_review_gpt62astra_r1.py` → `verify_review_gpt62astra_r1.out`:
  - **Computer-assisted exact (integer arithmetic):** for **both** permutation-operator conventions, $T=D_0D_1P_\pi$ equals $R\otimes R$ in the ordered halves $A=(0,4,2,6)$, $B=(1,3,7,5)$ on all 65,536 basis words. Also $R^4=D^{\otimes4}$, $R^8=I$, and $\operatorname{tr}R^k=(256,0,0,0,0,0,0,0)$ for $k=0..7$, hence $\dim H_j=32$ for every $j$ (L1).
  - **Numerical (float64), stress test of the construction:** I ran 56 cases, 7 per sector $m=0,\dots,7$. The cases were random, three zero blocks, a single nonzero block, rank-5 blocks, near-flat at perturbations $10^{-3}$ and $10^{-1}$, and one dominant block. All 35 cuts were checked in each case. Results:
    - The maximum sector residual is $1.1\times10^{-15}$ and the maximum flatness/unit-norm residual of $\phi$ is $2.2\times10^{-15}$.
    - $\max\|\psi-\phi\|/e_A(\psi)=0.56\le1$.
    - $\max_C\,[e_C(\phi)-e_C(\psi)-32\|\psi-\phi\|]$ and $\max_C\,[e_C(\phi)-e_C(\psi)-32e_A(\psi)]$ are both $\le-0.178<0$.
    - $\max E(\phi)/E(\psi)=1.003\le33$.
    - Orbit invariance of $e_C$ on sector vectors holds to $4\times10^{-16}$.

  These numbers only corroborate the analytic proof; the proof itself does not depend on them.

Replay (from `L4/`):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B ..\survey_checks.py
& $py -B .\verify_review_gpt62astra_r1.py > .\verify_review_gpt62astra_r1.out
```

## Remarks (non-blocking)

- The constant 33 is very loose: the tests suggest a ratio close to 1. Two improvements are available. First, $|\sigma-1|\le|\sigma^2-1|/(1+\sigma)$ can be kept. Second, the factor $\|M\|_{\rm op}+\|N\|_{\rm op}$ can use the actual operator norms. Neither is needed for the lemma.
- As the proof itself says, L4 does not give the sharp $2\sqrt3-3$ bound and does not exclude any eigenspace on its own. Every no-go still depends on a certified flat-slice margin (L3).

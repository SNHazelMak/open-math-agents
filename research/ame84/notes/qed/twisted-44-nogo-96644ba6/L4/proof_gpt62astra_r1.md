# L4 — Stability of projection onto the flat cycle cut

**Status: proved analytically for all eight eigenvalues of $T$, including $-i$.** No numerical or computer-assisted claims are used. The result transfers a lower bound from a flat slice to its sector; it does not establish that the slice has a positive margin.

Let $A=(0,4,2,6)$ and $B=(1,3,7,5)$. For a four-set $C$, let $F_C(v)$ be the coefficient matrix of $v$ with rows on $C$ and columns on its complement. Reshaping merely reindexes coefficients, so $\|F_C(v)\|_F=\|v\|_2$. By the definition of partial trace, $\rho_C(v)=F_C(v)F_C(v)^\dagger$. Set $E(v)=\max_C e_C(v)$ over balanced cuts; one side per complementary pair suffices because the two reduced states of a pure vector have the same Schmidt spectrum.

**Claim.** Every unit $\psi$ in $V_\mu=\ker(T-\mu I)$ admits a unit $\phi\in V_\mu$ with $\rho_A(\phi)=I_{256}/256$ and
$$
\|\psi-\phi\|_2\le e_A(\psi),\qquad
e_C(\phi)\le e_C(\psi)+32e_A(\psi)\quad\text{for every }C .
$$

**Proof.** Write $\mu=\exp(2\pi i m/8)$ and $X=16F_A(\psi)$. By L1 of `../plan.md`, in the two ordered half spaces there are orthogonal spectral decompositions with $32$-dimensional summands $H_j$, indexed modulo eight. Sector membership is exactly the block rule $X_j=X|_{H_j}:H_j\to H_{j+m}$.

For each $j$, take a full singular value decomposition $X_j=L_j\Sigma_j R_j^\dagger$ in orthonormal bases for these two spaces. This also covers a singular or zero block: take an orthonormal eigenbasis $r_k$ of $X_j^\dagger X_j$ with eigenvalues $\sigma_k^2$; the vectors $X_jr_k/\sigma_k$ for $\sigma_k>0$ are orthonormal in $H_{j+m}$. Complete them to a basis of that space, assigning the added vectors to the zero singular values. Equal domain and range dimensions guarantee exactly the required number of added vectors. Define $U|_{H_j}=L_jR_j^\dagger$. The ranges $H_{j+m}$ exhaust the orthogonal summands once each, so $U$ is unitary and obeys the same block rule as $X$.

Define $F_A(\phi)=U/16$. By L1, $\phi\in V_\mu$. It is a unit vector since $\|U/16\|_F^2=256/256=1$, and its cycle marginal is $UU^\dagger/256=I_{256}/256$. As $1+\sigma\ge1$ for every $\sigma\ge0$, we have $|\sigma-1|\le|\sigma^2-1|$, including at $\sigma=0$. Using Frobenius invariance under unitary changes of basis and summing over **all** block singular values with multiplicity gives
$$
\|\psi-\phi\|_2^2
=\frac{\|X-U\|_F^2}{256}
=\frac{1}{256}\sum_{j,k}(\sigma_{jk}-1)^2
\le\frac{1}{256}\sum_{j,k}(\sigma_{jk}^2-1)^2
=\frac{\|XX^\dagger-I_{256}\|_F^2}{256}
=e_A(\psi)^2 .
$$
The final equality uses $XX^\dagger=256\rho_A(\psi)$.

Now fix any balanced cut $C$, using the **same** $\phi$ throughout. Put $M=F_C(\psi)$ and $N=F_C(\phi)$. Both operator norms are at most their Frobenius norms, which equal one. The inequality $\|KZ\|_F\le\|K\|_{\rm op}\|Z\|_F$ follows by applying the operator-norm bound to each column and summing squares; taking adjoints gives its right-factor variant. Therefore
$$
\begin{aligned}
\|\rho_C(\psi)-\rho_C(\phi)\|_F
&=\|(M-N)M^\dagger+N(M-N)^\dagger\|_F\\
&\le(\|M\|_{\rm op}+\|N\|_{\rm op})\|M-N\|_F\\
&\le 2\|\psi-\phi\|_2 .
\end{aligned}
$$
The reverse triangle inequality for the two residuals from $I_{256}/256$, multiplied by $16$, yields $|e_C(\phi)-e_C(\psi)|\le32\|\psi-\phi\|_2$. Combining the estimates proves the claim.

**Consequence (proved).** Since $e_A(\psi)\le E(\psi)$, taking the maximum over $C$ gives $E(\phi)\le33E(\psi)$. If every unit cycle-flat $\phi$ in this sector has $E(\phi)\ge\delta>0$ (it suffices to bound the maximum on the mixed-cut representatives in L2), then every unit $\psi$ in the sector satisfies $E(\psi)\ge\delta/33$. This implication holds separately for each $\mu$ with $\mu^8=1$; it needs a flat-slice margin valid for the sector to which it is applied.

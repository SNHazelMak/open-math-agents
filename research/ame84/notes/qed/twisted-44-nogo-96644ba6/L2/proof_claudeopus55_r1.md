# L2 — Cycle-flat vectors as unitary block systems; AME test on 12 cut representatives

**Verdict: L2 is TRUE as stated in `plan.md`. Proof below. All steps are proved by hand.** The orbit table (§4) is also confirmed by computer-assisted exact integer arithmetic. The factorisation $T=R\otimes R$ and $\dim H_j=32$ belong to L1, which is assumed; the same script rechecks them exactly. A float64 consistency test on one random instance is supplied and labelled **numerical**. The proof does not depend on it.

Script: `L2/check_L2_claudeopus55_r1.py`. Output: `L2/check_L2_claudeopus55_r1.out`. Replay from `L2/`:

```powershell
& 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe' -B .\check_L2_claudeopus55_r1.py
```

## 0. Conventions

Sites are $0,\dots,7$ and each carries $\mathbb C^4$ with basis $|0\rangle,\dots,|3\rangle$. $P_\pi$ moves site $j$ to site $\pi(j)$, where $\pi=(0\,4\,2\,6)(1\,3\,7\,5)$; then $T=D_0D_1P_\pi$ with $D=\operatorname{diag}(1,1,-1,-1)$. This is the convention of `36426e0b…/draft_1.md`, §1 and `survey_checks.py`. Fix $m\in\mathbb Z/8$, $\zeta=e^{2\pi i/8}$, $\mu=\zeta^m$, and $V_\mu=\ker(T-\mu I)$. The target space $V=\ker(T+iI)$ is the case $m=6$. Everything below holds for all eight $m$.

The ordered halves are $A=(0,4,2,6)$ and $B=(1,3,7,5)$. Let $F_A(\psi)$ be the $256\times256$ matrix with entries $F_A(\psi)_{ab}=\langle a,b|\psi\rangle$. Here $a=(a_0,\dots,a_3)$ lists the digits at sites $0,4,2,6$, and $b$ lists the digits at sites $1,3,7,5$, each in that order. The map $F_A$ is a linear bijection $(\mathbb C^4)^{\otimes8}\to M_{256}(\mathbb C)$, and $\|F_A(\psi)\|_F=\|\psi\|_2$. Let $R=D_{\text{pos }0}\,P_{\text{shift}}$ on one half, where the shift moves position $k$ to $k+1 \bmod 4$. Let $H_j=\ker(R-\zeta^jI)$.

**From L1 (assumed; rechecked exactly by the script):**

1. $T=R\otimes R$ in the ordered $A|B$ split. The script checks $T|a,b\rangle=R|a\rangle\otimes R|b\rangle$ for all $4^8$ basis words.
2. $\operatorname{tr}R^k=0$ for $1\le k\le7$, so $\dim H_j=32$ for every $j$.

Two further facts are immediate. $R$ is a signed permutation matrix, so it is real orthogonal. It is therefore unitary and diagonalisable, with orthogonal eigenspaces. Since $R^8=I$, its eigenvalues are eighth roots of unity. Hence $\mathbb C^{256}=\bigoplus_{j\in\mathbb Z/8}H_j$ is an orthogonal decomposition.

For a set $C$ of four sites, $\rho_C(\psi)$ is the reduced state and $e_C(\psi)=16\|\rho_C-I/256\|_F$.

## 1. Pauli formula for the cut error (proved)

Let $\{\sigma_0,\dots,\sigma_{15}\}=\{\tau\otimes\tau'\}$, where $\tau,\tau'\in\{I,X,Y,Z\}$, act on $\mathbb C^4=\mathbb C^2\otimes\mathbb C^2$. These are Hermitian unitaries with $\operatorname{tr}(\sigma_s\sigma_t)=4\delta_{st}$. A Pauli string $S=\bigotimes_{c\in C}\sigma_{s_c}$ on $C$ is a Hermitian unitary on $(\mathbb C^4)^{\otimes4}\cong\mathbb C^{256}$. Distinct strings satisfy $\operatorname{tr}(SS')=256\,\delta_{SS'}$, because the trace factorises over sites. There are $16^4=65536=\dim M_{256}$ strings, and they are mutually orthogonal, so they form an orthogonal basis of $M_{256}$.

Expand $\rho_C=\sum_S c_SS$ with $c_S=\operatorname{tr}(\rho_CS)/256=\langle S\rangle_\psi/256$. Here $\langle S\rangle_\psi=\langle\psi|S\otimes I_{\bar C}|\psi\rangle\in\mathbb R$. For a unit $\psi$ we have $c_I=1/256$. Therefore
$$
e_C(\psi)^2=256\Big\|\tfrac1{256}\sum_{S\ne I}\langle S\rangle_\psi S\Big\|_F^2=256\cdot\tfrac{256}{256^2}\sum_{S\ne I}\langle S\rangle_\psi^2=\sum_{S\ne I}\langle S\rangle_\psi^2. \tag{1.1}
$$
In particular, $e_C(\psi)=0$ iff every nonidentity Pauli string supported in $C$ has zero expectation.

## 2. Cycle-flat vectors are exactly the elements of $\mathcal U_\mu$ (proved)

Call $\psi$ *cycle-flat* if it is a unit vector with $\rho_{\{0,2,4,6\}}(\psi)=I/256$, i.e. $e_{0246}(\psi)=0$.

Let $\mathcal U_\mu$ be the set of $256\times256$ unitaries with $UH_j=H_{j+m}$ for all $j$.

**Proposition 2.1.** The map $\psi\mapsto U=16F_A(\psi)$ is a bijection from the cycle-flat vectors of $V_\mu$ onto $\mathcal U_\mu$. Moreover, $U\in\mathcal U_\mu$ iff $U$ maps each $H_j$ into $H_{j+m}$ and every restriction $U_j:=U|_{H_j}:H_j\to H_{j+m}$ is unitary. The eight $U_j$ can be chosen independently in $U(32)$.

*Proof.*

**(a) Eigen-equation as a block rule.** In row-major vectorisation, $(R\otimes R)\psi$ has coefficient matrix $RF_A(\psi)R^{\mathsf T}$. Hence $T\psi=\mu\psi$ iff $RXR^{\mathsf T}=\mu X$ for $X=16F_A(\psi)$. Since $R^{\mathsf T}R=I$, this is equivalent to $RX=\mu XR$.

If $RX=\mu XR$ and $v\in H_j$, then $R(Xv)=\mu XRv=\zeta^{m+j}Xv$, so $XH_j\subseteq H_{j+m}$.

Conversely, suppose $XH_j\subseteq H_{j+m}$ for all $j$. Take $v\in H_j$. Then $RXv=\zeta^{j+m}Xv=\mu X(\zeta^jv)=\mu XRv$. The $H_j$ span $\mathbb C^{256}$, so $RX=\mu XR$.

**(b) Flatness as unitarity.** $(\rho_A)_{aa'}=\sum_b\psi_{ab}\overline{\psi_{a'b}}$, so $\rho_{0246}=F_AF_A^\dagger=XX^\dagger/256$. Thus $\rho_{0246}=I/256$ iff $XX^\dagger=I$. For a square matrix, that holds iff $X$ is unitary.

**(c) Bijection.** Let $\psi$ be cycle-flat in $V_\mu$. By (b), $U=16F_A(\psi)$ is unitary. By (a), $UH_j\subseteq H_{j+m}$. Since $U$ is injective and $\dim H_j=\dim H_{j+m}=32$ (L1), we get $UH_j=H_{j+m}$, so $U\in\mathcal U_\mu$.

Conversely, take $U\in\mathcal U_\mu$ and set $\psi=F_A^{-1}(U/16)$. Then $\|\psi\|_2=\|U\|_F/16=\sqrt{256}/16=1$. By (b), $\rho_{0246}(\psi)=I/256$. By (a), $T\psi=\mu\psi$. The two maps are mutually inverse because $F_A$ is a bijection.

**(d) Block description.** If $U\in\mathcal U_\mu$, each $U_j$ is an isometry between spaces of equal dimension 32, hence unitary.

Conversely, take arbitrary unitaries $U_j:H_j\to H_{j+m}$, $j\in\mathbb Z/8$. Define $U$ by $U|_{H_j}=U_j$ on the orthogonal decomposition $\bigoplus_jH_j$. Because $j\mapsto j+m$ is a permutation of $\mathbb Z/8$, the images $H_{j+m}$ are again pairwise orthogonal and span $\mathbb C^{256}$. Hence $U$ maps an orthonormal basis adapted to $\bigoplus H_j$ to an orthonormal basis, and is unitary. Also $UH_j=H_{j+m}$.

So $\mathcal U_\mu\cong U(32)^8$ via $U\mapsto(U_j)_j$, a compact nonempty set. $\square$

## 3. Error of a cycle-flat vector on any cut (proved)

**Proposition 3.1.** Let $U\in\mathcal U_\mu$ and $\psi=F_A^{-1}(U/16)$. Let $C$ be a 4-set of sites. Then
$$
e_C(\psi)^2=\frac1{256^2}\sum_{\substack{P\ne I,\ \operatorname{supp}P\subseteq C\cap A\\ Q\ne I,\ \operatorname{supp}Q\subseteq C\cap B}}\operatorname{tr}\!\big(U^\dagger PUQ^{\mathsf T}\big)^2 . \tag{3.1}
$$
$P$ ranges over Pauli strings on the ordered half $A$ (a $256\times256$ matrix with identity at positions outside $C\cap A$); $Q$ is defined likewise on $B$. Each trace is real. Hence $e_C(\psi)=0$ iff $\operatorname{tr}(U^\dagger PUQ^{\mathsf T})=0$ for all such pairs $P\ne I\ne Q$.

*Proof.* A Pauli string $S$ on $C$, padded with identities on $\bar C$, becomes $P\otimes Q$ in the ordered $A|B$ tensor split. Here $P=\bigotimes_k S_{A_k}$ and $Q=\bigotimes_k S_{B_k}$, with $S_s:=I$ for $s\notin C$. This correspondence is bijective. $S\ne I$ iff $(P,Q)\ne(I,I)$. Since $\psi_{ab}=U_{ab}/16$,
$$
\langle\psi|P\otimes Q|\psi\rangle=\frac1{256}\sum_{a,a',b,b'}\overline{U_{ab}}\,P_{aa'}\,U_{a'b'}\,Q_{bb'}
=\frac1{256}\sum (U^\dagger)_{ba}P_{aa'}U_{a'b'}(Q^{\mathsf T})_{b'b}=\frac1{256}\operatorname{tr}(U^\dagger PUQ^{\mathsf T}).
$$
The left side is real because $P\otimes Q$ is Hermitian.

If $Q=I$ and $P\ne I$, then $\operatorname{tr}(U^\dagger PU)=\operatorname{tr}P=0$. If $P=I$ and $Q\ne I$, then $\operatorname{tr}(U^\dagger UQ^{\mathsf T})=\operatorname{tr}Q=0$. Both use only that $U$ is unitary and that nonidentity Pauli strings are traceless. Substituting into (1.1) leaves exactly the mixed terms. $\square$

When $C\cap A=\varnothing$ or $C\cap B=\varnothing$, i.e. $C\in\{0246,1357\}$, the sum is empty and $e_C=0$. This matches flatness.

## 4. Reduction to 13 cut orbits (proved; table also computer-assisted exact)

**Lemma 4.1 (complements).** For a unit $\psi$, $e_C(\psi)=e_{\bar C}(\psi)$.

*Proof.* By the Schmidt decomposition, $\rho_C$ and $\rho_{\bar C}$ have the same nonzero eigenvalues with multiplicities. Both are $256\times256$, so their full spectra $(\lambda_i)$ coincide, including zeros. $e_C^2=256\sum_i(\lambda_i-1/256)^2$ is a spectral function. $\square$

**Lemma 4.2 (twisted invariance).** If $T\psi=\mu\psi$ with $\psi$ a unit vector, then $e_{\pi(C)}(\psi)=e_C(\psi)$.

*Proof.* $\pi(C)$ means $\{\pi(c):c\in C\}$. Let $O=\bigotimes_{s\in\pi(C)}O_s$ act on $\pi(C)$ and as the identity elsewhere. Since $P_\pi$ carries the factor at site $j$ to site $\pi(j)$, $P_\pi^\dagger OP_\pi=\bigotimes_{c\in C}O_{\pi(c)}$, acting at sites $c$.

Next, $D_0D_1$ is a product of on-site unitaries. Hence $(D_0D_1)^\dagger O(D_0D_1)=\bigotimes_s O'_s$ with $O'_s=D^\dagger O_sD$ for $s\in\{0,1\}\cap\pi(C)$ and $O'_s=O_s$ otherwise. Factors outside $\pi(C)$ stay the identity.

Now $D=Z\otimes I$ in the qubit splitting $|2h+l\rangle=|h\rangle|l\rangle$. So $D^\dagger\sigma_sD=\pm\sigma_s$ for each of the 16 site Paulis. For a Pauli string $S$ on $\pi(C)$ we get $T^\dagger ST=\pm S^{\pi}$, where $S^\pi$ is the string on $C$ with factor $S_{\pi(c)}$ at site $c$. The map $S\mapsto S^\pi$ is a bijection between nonidentity Pauli strings on $\pi(C)$ and on $C$.

Since $T\psi=\mu\psi$ and $|\mu|=1$, $\langle S\rangle_\psi=\langle S\rangle_{T\psi}=\langle\psi|T^\dagger ST|\psi\rangle=\pm\langle S^\pi\rangle_\psi$. Squaring and summing in (1.1) proves the claim. $\square$

So, for $\psi\in V_\mu$, $e_C$ depends only on the orbit of the cut $\{C,\bar C\}$ under $\langle\pi\rangle\cong\mathbb Z/4$. Name each cut by its side containing 0.

**Burnside count (proved by hand).** A cut is fixed by a permutation $g$ iff $g(C)=C$ or $g(C)=\bar C$.

- **$g=\pi$.**
  - $\pi(C)=C$ makes $C$ a union of $\pi$-cycles, so $C=0246$.
  - $\pi(C)=\bar C$ forces $\pi^2(C)=C$, so $C$ is a union of two $\pi^2$-cycles. These cycles are $\{0,2\},\{4,6\},\{1,7\},\{3,5\}$, and $\pi$ swaps $\{0,2\}\leftrightarrow\{4,6\}$ and $\{1,7\}\leftrightarrow\{3,5\}$. So $C$ takes one $\pi^2$-cycle from each swapped pair. The cuts are $0127$ and $0235$.
  - Total: 3. The same holds for $\pi^3=\pi^{-1}$.
- **$g=\pi^2$.**
  - $\pi^2(C)=C$: $C$ is a union of two of the four 2-cycles. That gives $\binom42=6$ sets, i.e. 3 cuts: $0246$, $0127$, $0235$.
  - $\pi^2(C)=\bar C$: $C$ contains exactly one point of each 2-cycle. That gives $2^4=16$ sets, i.e. 8 cuts.
  - Total: 11.

There are $(35+3+11+3)/4=13$ orbits:

- 3 fixed cuts (orbit size 1);
- $(11-3)/2=4$ orbits of size 2;
- $(35-3-8)/4=6$ orbits of size 4.

**Orbit table (computer-assisted exact; each arrow is a one-line hand check: apply $\pi$, then take the side containing 0).**

| rep | orbit |
|---|---|
| 0123 | 0123 → 0125 → 0257 → 0237 |
| 0124 | 0124 → 0157 → 0267 → 0456 |
| 0126 | 0126 → 0346 → 0247 → 0137 |
| 0127 | 0127 (fixed) |
| 0134 | 0134 → 0156 |
| 0135 | 0135 → 0256 → 0146 → 0234 |
| 0136 | 0136 → 0347 |
| 0145 | 0145 → 0567 |
| 0147 | 0147 → 0167 → 0345 → 0356 |
| 0235 | 0235 (fixed) |
| 0236 | 0236 → 0467 → 0245 → 0357 |
| 0246 | 0246 (fixed) |
| 0367 | 0367 → 0457 |

The orbit sizes sum to $6\cdot4+4\cdot2+3\cdot1=35$, so every cut appears exactly once. Removing the cycle cut $0246$ leaves exactly
$$
\mathcal C=\{0123,0124,0126,0127,0134,0135,0136,0145,0147,0235,0236,0367\}.
$$
For example, $\pi(0123)=\{4,3,6,7\}$, whose complement is $0125$. Also $\pi(0127)=\{4,3,6,5\}=\overline{0127}$, and $\pi(0235)=\{6,7,1,4\}=\overline{0235}$.

## 5. Statement of L2 and assembly (proved)

**Theorem (L2).** Let $\mu=\zeta^m$.

1. The cycle-flat unit vectors of $V_\mu$ are exactly $\psi=F_A^{-1}(U/16)$ with $U\in\mathcal U_\mu$, i.e. eight independent unitary blocks $U_j:H_j\to H_{j+m}$ (Proposition 2.1).
2. Such a $\psi$ is AME(8,4) iff, for every $C\in\mathcal C$ and all Pauli strings $P\ne I$ on $A$ supported in $C\cap A$ and $Q\ne I$ on $B$ supported in $C\cap B$,
$$\operatorname{tr}(U^\dagger PUQ^{\mathsf T})=0 .$$

*Proof of 2.* AME means $e_C=0$ for all 35 cuts. By Lemmas 4.1–4.2 and the orbit table, this is equivalent to $e_C=0$ for the 13 representatives. The value $e_{0246}=0$ holds by flatness. For the 12 representatives in $\mathcal C$, apply Proposition 3.1. $\square$

**Remarks.**

- **Same $U$ for every cut.** The 12 families of equations constrain one common $U$. Lemma 4.2 transfers errors between cuts only for genuine $T$-eigenvectors. It is not a licence to choose separate unitaries for different cuts.
- **Quantitative form.** By (3.1), $\max_{C\in\mathcal C}e_C(\psi)^2=256^{-2}\max_C\sum_{P,Q}\operatorname{tr}(U^\dagger PUQ^{\mathsf T})^2$. Any certified positive lower bound on this over the compact set $\mathcal U_\mu\cong U(32)^8$ is the L3/L4 input.
- **Sign of the transpose.** $Q^{\mathsf T}=(-1)^{y(Q)}Q$, where $y(Q)$ counts the qubit $Y$ factors. So the condition may equivalently be written $\operatorname{tr}(U^\dagger PUQ)=0$. The transpose comes from the row-major convention in §3.
- **Number of equations per cut.** For $|C\cap A|=k$ there are $(16^k-1)(16^{4-k}-1)$ real trace equations. With $A=\{0,2,4,6\}$, the twelve representatives split as follows:

  | $k$ | equations per cut | representatives |
  |---|---|---|
  | 2 | $255^2=65025$ | 0123, 0127, 0134, 0136, 0145, 0147, 0235, 0367 |
  | 3 | $4095\cdot15=61425$ | 0124, 0126, 0236 |
  | 1 | $15\cdot4095=61425$ | 0135 |

  Total: $8\cdot65025+4\cdot61425=765900$ equations.

## 6. Numerical consistency check (numerical; not used in the proof)

Take $m=6$ ($\mu=-i$). The script builds orthonormal bases of the $H_j$ from the spectral projectors $\tfrac18\sum_k\zeta^{-jk}R^k$. It draws eight QR-random $32\times32$ unitaries, forms $U\in\mathcal U_{-i}$ and $\psi=F_A^{-1}(U/16)$, and finds:

| quantity | value |
|---|---|
| $\|\psi\|$ | $1$ |
| $\|T\psi+i\psi\|$ | $1.1\times10^{-15}$ |
| $e_{0246}$ | $1.4\times10^{-15}$ |
| max one-sided nonidentity Pauli expectation (all 70 four-sets) | $1.1\times10^{-16}$ |
| max $\lvert e_C^2-\sum_{\rm mixed}\langle S\rangle^2\rvert$ | $9\times10^{-15}$ |
| sampled $\lvert\langle P\otimes Q\rangle-\operatorname{tr}(U^\dagger PUQ^{\mathsf T})/256\rvert$ | $1.8\times10^{-17}$ |
| $\max\lvert e_C-e_{\bar C}\rvert$ | $2.2\times10^{-16}$ |
| max spread of $e_C$ within a $\pi$-orbit | $1.1\times10^{-16}$ |

For this random block unitary, the other cut errors lie in $[0.963,1.006]$: a generic element of $\mathcal U_{-i}$ is far from AME. This is a sanity check only, not evidence about L3.

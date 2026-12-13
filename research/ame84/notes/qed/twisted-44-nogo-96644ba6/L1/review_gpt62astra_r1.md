# Review of L1 proof (`proof_gpt62astra_r1.md`), round 1

**Verdict: accept.** The proof is correct and proves exactly L1 as stated, with no extra hypotheses.

## Scripts
The proof cites no scripts and says it is purely analytic. To check it independently, I wrote `verify_L1_review_r1.py` (output in `verify_L1_review_r1.out`). It builds $T$ directly from the target definition, using the convention of `notes/aletheia/36426e0b-.../draft_1.md` §1: site $j$ moves to $\pi(j)$, then $D$ acts at sites 0 and 1. It does not reuse the proof's $R$.

## Step-by-step check
1. **$T=R\otimes R$ in cycle order** (proved; also computer-checked exactly). The content at site 6 moves to site 0 and site 5 moves to site 1. $D$ then acts on the incoming digit at the first position of each cycle, which gives $R|x_0x_1x_2x_3\rangle=d(x_3)|x_3x_0x_1x_2\rangle$ on each half. Script check: $\mathrm{flat}(Tv)=R\,\mathrm{flat}(v)\,R^{\mathsf T}$ for a random complex $v$. The checks $R^4=D^{\otimes4}$, $R^8=I$, $T^4=D^{\otimes8}$, and that $R$ is orthogonal all pass. Under the opposite permutation convention, the traces of $T^k$ are identical, so the conclusion does not depend on the convention.
2. **$\operatorname{tr}R^k=0$ for $1\le k\le7$** (proved). A word fixed by rotation by $k$ is constant on residues mod $g=\gcd(4,k)$. Among the $k$ consecutive sign positions, each residue class mod $g$ occurs $k/g$ times, because $g\mid k$. So the sum factors as $(\sum_a d(a)^{k/g})^g$. The values of $k/g$ are $1,1,3,1,5,3,7$, all odd. Each factor is therefore $1+1-1-1=0$. Exact computation: $\operatorname{tr}R^k=(256,0,\dots,0)$.
3. **$\dim H_j=32$** (proved). $R^8=I$, so $R$ is diagonalizable with spectrum in the eighth roots of unity. The averaging projector is standard, and its trace is $256/8=32$. The script's trace and rank checks both give 32 for every $j$.
4. **Flattening** (proved). Expanding $T\psi$ gives $M\mapsto RMR^{\mathsf T}$. Since $R^{\mathsf T}=R^{-1}$, the eigencondition is $RM=\zeta^mMR$. This gives $MH_j\subseteq H_{j+m}$, and the converse holds via $H=\bigoplus_j H_j$. The script checks, for random states in every $V_m$, that $RM=\zeta^mMR$ and $P_{j+m}MP_j=MP_j$. A random block-built $M$ in $\bigoplus_j\mathrm{Hom}(H_j,H_{j+m})$ (tested for $m=3$) yields a $T$-eigenvector. The side remark about tensor pairing ($H_j$ on the right pairs with $H_{m-j}$ on the left) is also correct: $w^{\mathsf T}v=\langle\bar w,v\rangle$ and $\bar H_b=H_{-b}$. The corollary $\dim V_m=8192$ matches the exact traces of $T^k$: $(65536,0,\dots,0)$.
5. **Equivalences** (proved).
   - $L=S^{\otimes4}$ on the A-sites, with $SDS^{-1}=-D$. $L$ commutes with $P_\pi$ because $\pi$ preserves A. Only $D_0$ is conjugated, so $LTL^{-1}=-T$ and $V_m\to V_{m+4}$.
   - $K$ commutes with the real matrix $T$, so $V_m\to V_{-m}$.
   - $L$ is a product of local unitaries, so $\rho_C\mapsto L_C\rho_CL_C^\dagger$ and $e_C$ is preserved cut by cut. Also $\rho_C(K\psi)=\overline{\rho_C(\psi)}$.
   - The orbits $\{0,4\},\{2,6\},\{1,3,5,7\}$ correspond to $\{1,-1\}$, $\{i,-i\}$ and $\{\zeta,\zeta^3,\zeta^5,\zeta^7\}$.

   Numerically, the error vectors of all 35 labelled cuts agree for $\psi$, $L\psi$ and $K\psi$ for every $m$.

## Attempts to falsify
- I tried the other permutation convention: same traces.
- I checked whether the claims hold for every $j$ and $m$ (not just $m=6$): they do.
- I checked whether $L$ really commutes with $P_\pi$, which needs the local factor to be constant on each cycle: it is.
- I checked whether $K$ maps eigenspaces correctly, which needs $T$ to be real: it is.

None of these found a problem.

## Minor remarks (not gaps)
- The phrase "the geometric sum is either 1 or 0" relies on $R$ being diagonalizable. That follows from orthogonality, or from $R^8=I$, and both are stated.
- The target space $V=\ker(T+iI)$ is $V_6$. L1 transfers any bound on $V_6$ to $V_2$ only. It says nothing about the other classes, and the proof correctly claims nothing more.

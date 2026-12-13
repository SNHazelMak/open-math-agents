# L1 — Equal cycle blocks and equivalence of characters

**Status: proved analytically for all eight eigenvalues.** No numerical or computer-assisted claims are needed. Write $\zeta=e^{2\pi i/8}$ and take character indices modulo eight.

### One twisted cycle

Use the ordered halves $A=(0,4,2,6)$ and $B=(1,3,7,5)$. Identify each half with $H=(\mathbb C^4)^{\otimes4}$ using that order. Write $d(0)=d(1)=1$ and $d(2)=d(3)=-1$. Moving each site to its successor and then applying $D$ at the first position gives on **each** half the real orthogonal signed permutation

$$
R|x_0,x_1,x_2,x_3\rangle=d(x_3)|x_3,x_0,x_1,x_2\rangle .
$$

The two disjoint cycles act independently, so in these coordinates $T=R\otimes R$. In four steps each digit supplies one sign and the word returns, so $R^4=D^{\otimes4}$ and $R^8=I$.

For $1\le k\le7$, let $g=\gcd(4,k)$. A word contributes to $\operatorname{tr}R^k$ exactly when it is fixed by rotation by $k$, i.e. its digits are constant on the residue classes modulo $g$. Denote these $g$ freely chosen digits by $a_0,\dots,a_{g-1}$. Its sign after $k$ steps is $\prod_{s=1}^k d(x_{-s\bmod 4})$. Each residue class modulo $g$ occurs $k/g$ times among those consecutive indices. Summing over the fixed words gives

$$
\operatorname{tr}R^k=\left(\sum_{a=0}^3 d(a)^{k/g}\right)^g=0:
$$

$k/g$ is odd for all seven values (for odd $k$ this is immediate; for $k=2,4,6$ the ratios are $1,1,3$). Now $H_j=\ker(R-\zeta^j I)$ has projector $8^{-1}\sum_{k=0}^7\zeta^{-jk}R^k$: on an eigenvector of this orthogonal operator the geometric sum is either $1$ or $0$, and $R^8=I$ exhausts the possible eigenvalues. Only $\operatorname{tr}R^0=256$ contributes to its trace. Hence $\dim_{\mathbb C}H_j=32$ for every $j$.

### Cycle-cut flattening

Use the ordinary coefficient matrix $M=(\psi_{a,b})$ with computational-basis rows on $A$ and columns on $B$, acting **linearly** on column vectors; multiplying it by $16$ makes no difference to the following rule. Acting by $T$ replaces $M$ by $RMR^{\mathsf T}$ by expansion in those bases. Since $R^{\mathsf T}=R^{-1}$, the eigencondition $T\psi=\zeta^m\psi$ is precisely $RM=\zeta^m MR$. Applying this identity to $v\in H_j$ gives $RMv=\zeta^{j+m}Mv$. Conversely, if $MH_j\subseteq H_{j+m}$ for every $j$, the intertwiner identity holds on each $H_j$ and hence on their direct sum $H$. Thus the allowed flattenings are exactly

$$
\bigoplus_{j\bmod 8}\operatorname{Hom}_{\mathbb C}(H_j,H_{j+m}).
$$

In particular every eigenspace $V_m=\ker(T-\zeta^m I)$ has complex dimension $8\cdot32^2=8192$. The additive shift is for the **matrix map**. In the **tensor** decomposition a right ket in $H_j$ instead pairs with a left ket in $H_{m-j}$; there is no conflict because writing a simple tensor as a coefficient matrix uses a transpose, not an adjoint.

### Equivalence preserves the entire labelled cut-error list

Let $S$ exchange $0\leftrightarrow2$ and $1\leftrightarrow3$ on one digit. Then $SDS^{-1}=-D$. Apply $S$ on all four sites of $A$ and the identity on $B$, calling the product unitary $L$. It commutes with $P_\pi$ because its local factors are constant on each cycle, and conjugating $D_0D_1$ changes the sign at site $0$ only. Thus $LTL^{-1}=-T$, and the involution $L$ bijects $V_m$ with $V_{m+4}$. For any cut $C$, the reduced state transforms to $L_C\rho_C L_C^\dagger$, preserving $e_C$.

Computational-basis conjugation $K$ commutes with the real matrix $T$, and is an antiunitary involution carrying $V_m$ onto $V_{-m}$. Partial trace commutes with entrywise conjugation in the product basis, so $\rho_C(K\psi)=\overline{\rho_C(\psi)}$. Conjugation preserves the Frobenius norm and fixes $I/256$, hence preserves $e_C$ as well.

The orbits of $m\mapsto m+4$ and $m\mapsto-m$ correspond to $\{1,-1\}$, $\{i,-i\}$, and $\{\zeta,\zeta^3,\zeta^5,\zeta^7\}$. Within each class these maps give identical sets of attainable **labelled** error vectors on unit states. In particular any bound on $V_6$ (eigenvalue $-i$) transfers to $V_2$ (eigenvalue $i$). No inequivalence between different classes is claimed; L1 itself excludes no AME state.

**Project references.** The site action and sign convention agree with `notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md`, §1. The coefficient-matrix convention is that of `notes/aletheia/necessary-conditions/draft_2.md`, Lemma 1.1. The digit-relabel/conjugation equivalences and the corresponding `(4, 4)` / `AA` census are recorded in `teams/427f0a7b-93f0-48e3-accb-b5caec2fdcb9/census/notebook.md`, Session 1, and its `sectors.tsv`. The proof above does not rely on the census or an external theorem about AME states.

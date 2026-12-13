# L2 — Cycle-flat tensors and the mixed Pauli equations

**Status: proved, assuming L1.** The finite cut partition in §3 is computer-assisted exact. The equivalence holds for all eight eigenvalues $\mu=\zeta^m$, where $\zeta=e^{2\pi i/8}$; the requested eigenspace has $m=6$. There is no numerical step.

### 1. Cycle flatness is block unitarity (proved)

Use the ordered halves $A=(0,4,2,6)$ and $B=(1,3,7,5)$. In their computational bases write
$$
\psi=\sum_{a,b}F_{ab}|a\rangle_A|b\rangle_B,\qquad U=16F.
$$
Each half has dimension $d=4^4=256$. On each, let $R$ be its cycle shift followed by $D$ at its first position, so $T=R\otimes R$. Denote the $\zeta^j$-eigenspace of $R$ by $H_j$, with superscript $A$ or $B$ to distinguish the copies. All indices on $H_j$ are modulo eight. By L1 of `..\plan.md`, the eight spaces on either side give an orthogonal decomposition with dimension 32 each, and
$$
T\psi=\mu\psi\quad\Longleftrightarrow\quad U H_j^B\subseteq H_{j+m}^A\quad(0\le j<8).
$$
In these fixed bases $R$ is real orthogonal: the coefficient equation is $RUR^{\mathsf T}=\mu U$, or $RU=\mu UR$. This specifies the sign of the shift on the column index.

Taking the partial trace over $B$ gives $\rho_A=FF^\dagger$. Thus flatness on $A|B$ means $UU^\dagger=I_d$, which for a square matrix is equivalent to unitarity. A unitary satisfying the displayed block rule restricts to an isometry $U_j:H_j^B\to H_{j+m}^A$; it is onto because the two dimensions are equal. Conversely any eight such unitary maps assemble into one unitary $U$ because their domains and ranges separately form orthogonal decompositions of the full halves. Its unique inverse flattening $F_A^{-1}(U/16)$ has norm squared $\operatorname{tr}(U^\dagger U)/256=1$, is in the stated eigenspace by L1, and is flat on $A|B$. This is a bijection of vectors, not just rays.

### 2. A flat marginal is a set of mixed trace equations (proved)

Identify each ququart's computational basis with two bits. Use the 16 phase-free Hermitian site labels $\{I,X,Y,Z\}^{\otimes2}$, including the identity. A half string is a product of four site labels; its support consists of the sites with nonidentity labels. In particular, “supported on” means *contained in*, not necessarily equal to.

For half strings $P$ on $A$ and $Q$ on $B$, the coefficient matrix of $(P\otimes Q)\psi$ is $PFQ^{\mathsf T}$: its $(a,b)$ entry is $\sum_{a',b'} P_{aa'}F_{a'b'}Q_{bb'}$. Hence
$$
r(P,Q):=\langle\psi|P\otimes Q|\psi\rangle
=\operatorname{tr}(F^\dagger P F Q^{\mathsf T})
=\frac1{256}\operatorname{tr}(U^\dagger P U Q^{\mathsf T}).
$$
The transpose here is in the **computational basis**, not the spectral block basis. If $U$ is unitary, cyclicity gives $r(P,I)=\operatorname{tr}(P)/256$ and $r(I,Q)=\operatorname{tr}(Q^{\mathsf T})/256$. These are zero for any nonidentity string on the indicated side.

Fix a four-set $C$. Its site-label products $S$ form a Hermitian operator basis with $\operatorname{tr}(SS')=256\,\delta_{S,S'}$: this follows by tensoring the one-qubit trace identity, and there are $16^4=256^2$ labels. Extend $S$ by the identity off $C$ and factor this extension in the ordered split as $P\otimes Q$. These factorizations run bijectively through the pairs with $\operatorname{supp}P\subseteq C\cap A$ and $\operatorname{supp}Q\subseteq C\cap B$. By partial trace $\operatorname{tr}(\rho_C S)=r(P,Q)$. Expanding in the basis yields
$$
\rho_C-I_d/d=\frac1d\sum_{S\ne I}r(P,Q)S,\qquad
e_C^2=256\|\rho_C-I_d/d\|_F^2=\sum_{S\ne I}|r(P,Q)|^2.
$$
Thus on the cycle-flat slice $\rho_C=I_d/d$ if and only if $\operatorname{tr}(U^\dagger P U Q^{\mathsf T})=0$ for all supported pairs with **both** $P\ne I$ and $Q\ne I$. No other nonidentity expectation remains to be tested.

### 3. Why twelve four-sets suffice

**Proved.** For a $T$-eigenvector the full density matrix is unchanged by $T$. After permuting by $\pi$, the marginal on $\pi(C)$ is the marginal on $C$ with sites relabelled; the subsequent product gates only conjugate it by local unitaries there, since gates off $\pi(C)$ disappear in the partial trace. Consequently $e_{\pi(C)}=e_C$. Also $e_{C^c}=e_C$: the two marginals of this pure vector have the same eigenvalues (the squared singular values of the $C|C^c$ coefficient matrix), and their dimensions agree. Neither identity requires an invariant individual Pauli string.

**Computer-assisted exact census.** Represent each unordered cut by its side containing site 0. Apply $\pi$ and take the complement if necessary to return to this convention. The disjoint orbits, in this step order, are:

```text
0123 0125 0257 0237
0124 0157 0267 0456
0126 0346 0247 0137
0127
0134 0156
0135 0256 0146 0234
0136 0347
0145 0567
0147 0167 0345 0356
0235
0236 0467 0245 0357
0246
0367 0457
```

`check_orbits_gpt62astra_r1.py` generates the rows from the two literal cycles, checks that each closes at its first entry, checks disjointness, and compares their union with all four-sets containing 0. The output is `check_orbits_gpt62astra_r1.out` (replay in this directory: `python -B .\check_orbits_gpt62astra_r1.py`). This independently confirms the representatives in `..\survey_checks.out`.

**Conclusion (proved).** The singleton row $0246$ is the cycle cut and is flat by §1. The other twelve first entries are precisely $0123,0124,0126,0127,0134,0135,0136,0145,0147,0235,0236,0367$. An AME vector satisfies every mixed equation there by §2. Conversely, if the **same** block unitary $U$ satisfies those equations on each representative, §2 gives flatness there and §3 propagates it to every cut, proving its inverse flattening is AME. This equivalence alone neither proves infeasibility nor supplies a positive lower bound.

# C2 — Determinant comparisons preserve feasibility

**Proved for the full C1 system.** If the physical solution set is nonempty, a *single* physical solution maximizes the same determinant used to construct the C1 chart and to compare all its symmetry images. This gives both sets of constraints at once. For a subsystem of whole cut orbits containing `0127`, the statement applies with its setwise stabilizer, not automatically with the full group. This proves C2, not L3.

## 1. Act on physical solutions before choosing coordinates (proved)

Use the real high-bit Hadamard basis of C1. Write $n=256$, $\mu=-i$, and $U=16F_A(\psi)$. For a choice $\mathcal I$ of mixed cut orbits let $X_{\mathcal I}$ consist of the unitary $U$ with $RUR^{-1}=\mu U$ for which the specified cuts are flat. This is a closed subset of $U(n)$: the character condition is linear and each reduced density matrix is continuous in $U$. It is compact, and C1 identifies its nonemptiness with feasibility of the corresponding lifted system. In particular, we do not require a symmetry to permute the individual retained Pauli labels.

Let $P$ rotate positions within a half by $j\mapsto j+1\bmod 4$, $D_j$ flip the high bit at position $j$, and $J$ reverse positions by $j\mapsto 3-j$. Then $R=D_0P$, $R^4=\prod_j D_j$, $R^8=I$, and
$$
JRJ^{\mathsf T}=D_3P^{-1}=P^{-1}D_0=R^{-1}.
$$
Consider $S(U)=RU$ and $F(U)=J\overline U J^{\mathsf T}$. Both preserve unitarity. The character condition for $S(U)$ follows by left multiplying that of $U$ by $R$. Since $R$ is real,
$$
R F(U)R^{-1}=J(R^{-1}\overline U R)J^{\mathsf T}
=\overline\mu^{-1}F(U)=\mu F(U).
$$
Thus conjugation in $F$ is essential for preserving this character. The relations $S^8=F^2=1$ and $FSF=S^{-1}$ show that every element of $G=\langle S,F\rangle$ has the form $S^kF^\epsilon$, $0\le k<8$, $\epsilon\in\{0,1\}$.

On the tensor, $S$ permutes the sites of $A$ and applies an on-site unitary, whereas $F$ permutes both halves and conjugates the tensor. Site permutations relabel marginals; on-site unitaries conjugate them by unitaries on the retained sites; complex conjugation conjugates their entries. All preserve flatness on the transported cut. Hence $G$ preserves the full physical solution set. For a subsystem the identical argument gives invariance under $G_{\mathcal I}=\{g\in G:g\mathcal I=\mathcal I\}$, using flatness of complementary cuts for pure balanced splits and simultaneous cyclic covariance as in L2.

**Computer-assisted exact, for the two ten-orbit candidates only:** [`verify_cut_symmetries.py`](../verify_cut_symmetries.py) and its [integer replay](../verify_cut_symmetries.out) check all 70 oriented four-sets. In particular, $S$ sends the two extra labels `0134,0367` of $\mathcal I_0$ to `0145,0136` of $\mathcal I_1$, and interchanges the two candidates; $F$ preserves each. Thus their individual stabilizer is $\langle S^2,F\rangle$: precisely the words with even $k$ preserve a chosen candidate. The full-system proof needs no cut enumeration beyond C1.

## 2. A simultaneous representative (proved)

Assume $X_{\mathcal I}\ne\varnothing$ and take $U_*$ maximizing $d(U)=|\det(I+U_0^\dagger U)|$ on this **physical** compact set. For any one of its members $U$, every $zU$ with $|z|=1$ is also a member. The polynomial $\det(I+zU_0^\dagger U)$ has constant coefficient $1$, so some such $z$ is not a root. Consequently $d(U_*)>0$. Put
$$
V_*=U_0^\dagger U_*,\qquad H_*=-i(V_*-I)(V_*+I)^{-1}.
$$
$V_*$ commutes with $R$ since $U_0,U_*$ have the same character. Its eigenvalues $e^{i\theta_j}$ are not $-1$, so $H_*$ is Hermitian with eigenvalues $h_j=\tan(\theta_j/2)$, commutes with $R$, and satisfies $V_*(I-iH_*)=I+iH_*$. All the chosen Pauli equations hold since $U_0V_*=U_*$.

It matters that the C1 gauge and shell hold at **this** maximizer. The entire C1 local orbit of $U_*$ lies in $X_{\mathcal I}$: repeated on-site gates on a half commuting with its twist commute with $R$, and the corresponding left and right multiplications preserve flatness of each cut separately. Thus $U_*$ is also a maximum on its own local orbit. Explicitly:

- For a right path $V_*e^{itK}$ with Hermitian local generator $K$, the log-modulus derivative is $\operatorname{Re}\operatorname{tr}((I+V_*)^{-1}V_*iK)=-\operatorname{tr}(H_*K)/2$, since $(I+V_*)^{-1}V_*=(I+iH_*)/2$. For the left path $U(t)=e^{itK}U_*$, cyclicity gives the same formula with $U_0^\dagger K U_0$. These derivatives vanish, giving precisely the C1 orthogonality equations (identity and seven collective nonidentity generators from each side, counting the identity once).
- On the phase orbit the normalized real polynomial in sines and cosines $p(t)=\prod_j(\cos(t/2)-h_j\sin(t/2))$ satisfies $|p(t)|=d(e^{it}U_*)/d(U_*)\le1$ and $p(0)=1$. This is the phase-maximum hypothesis of the [Cayley proof, §2](../../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/draft_1.md). Its endpoint derivative bound gives $(n+\operatorname{tr}H_*^2)/4=-p''(0)\le(n/2)^2$, hence $\operatorname{tr}H_*^2\le65{,}280$.
- The lower bound $\operatorname{tr}H_*^2\ge3840/17$ in C1 holds at **every** finite Cayley point flat on `0127` (same Cayley proof, §4). It therefore holds here. No shell constraint was assumed when maximizing.

Finally $g(U_*)\in X_{\mathcal I}$ for each $g\in G_{\mathcal I}$, so $d(g(U_*))\le d(U_*)$. Squaring and substituting $U_*=U_0V_*$ gives, simultaneously,
$$
|\det(I+V_*)|^2-|\det(I+U_0^\dagger g(U_0V_*))|^2\ \ge 0
\qquad(g\in G_{\mathcal I}).
$$
For the full set $G_{\mathcal I}=G$ as claimed. Conversely, dropping the added inequalities from a feasible point recovers a C1 solution. This proves the equivalence in both directions. Neither the images $g(U_*)$ nor an arbitrary symmetry translate of a chart point need satisfy the gauge; the right-hand determinants are defined even at a Cayley pole. Ties are allowed and no fixed-point condition is imposed.

## 3. Exact remaining system (proved description; feasibility open)

In the real and imaginary parts of the auxiliary centralizer entries, each comparison is a rational real polynomial inequality of degree at most $512$: $U_0$ is Gaussian monomial, $R,J$ are permutation matrices, and entrywise conjugation is real-linear. Each determinant has degree at most $256$, and its squared modulus is its product with its conjugate. No numerical calculation enters the argument.

What remains for C3 is real feasibility with $H$ in C1's $8{,}177$ gauged Hermitian coordinates, $V$ in its $16{,}384$ real centralizer coordinates, $V(I-iH)=I+iH$, all $299{,}140$ equations $q_w(V)=0$, $3840/17\le\operatorname{tr}H^2\le65{,}280$, and the above comparisons for $G$. No contradiction or common zero for that system follows from the choice of representative.

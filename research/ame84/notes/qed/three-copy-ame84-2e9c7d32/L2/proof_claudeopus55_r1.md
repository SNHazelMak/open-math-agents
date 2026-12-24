# L2 — proof (prover claudeopus55, round 1)

**Verdict: the lemma is TRUE. Proof below; no counterexample.** Each claim carries one label: **[proved]** (a hand proof is given here), **[computer-assisted exact]** (exact integer or rational arithmetic in a saved script, with its output saved next to it), or **[cited]**. Nothing in the proof depends on floating-point numerics.

Scripts and outputs are in this directory (`…/three-copy-ame84-2e9c7d32/L2/`). Run each with `python -B <script>` from this directory:

| script | output | role |
| --- | --- | --- |
| `l2_reduction_check.py` | `l2_reduction_check.out` | (C1)–(C6): copy deletion, the order-72 group, orbit counts and consistency, Gram determinant, Clifford/Sp(4,2) orbit count |
| `l2_transposed_local_check.py` | `l2_transposed_local_check.out` | (B0): local identities for the transposed family |
| `l2_block_check.py` | `l2_block_check.out` | (B1)–(B3): block dimensions, and the map from $F$ to Appendix-A matrix entries |
| `l2_ame_controls.py` | `l2_ame_controls.out` | sanity control on genuine AME(4,3), AME(5,2) and AME(6,2) states |

Source: P. Pandya, arXiv:2612.37243v1 (22 Dec 2026), saved as `../pandya-2612.37243v1.{html,pdf}`. I use §3.1 (letters, $\mathcal L$, the order-72 group, Lemma 1) and Appendix A (the families $X,Y,M$ and $X',Y',A',B',C',D'$, together with their test spaces).

---

## 0. The relaxation and the statement

**Notation.** $n=8$, $d=4$, $\mathcal H=(\mathbb C^4)^{\otimes 8}$. There are three replicas $1,2,3$ (written $0,1,2$ in the scripts), so the full space is $\mathcal H^{\otimes 3}=\bigotimes_{i=1}^8(\mathbb C^4)^{\otimes 3}_i$.

- For $\pi\in S_3$, let $P(\pi)$ act on $(\mathbb C^4)^{\otimes3}$ by $P(\pi)|y_1y_2y_3\rangle=|x\rangle$, where $x_{\pi(j)}=y_j$. Then $P(\pi)P(\sigma)=P(\pi\sigma)$ and $P(\pi)^\dagger=P(\pi)^T=P(\pi^{-1})$.
- For a word $g=(g_1,\dots,g_8)\in S_3^8$, let $W_g=\bigotimes_iP(g_i)$. The global replica permutation is $P_\pi:=W_{(\pi,\dots,\pi)}$.
- The letters are Pandya's $e,r,r^2,s,rs,r^2s$ with $r=(123)$ and $s=(12)$. The even letters are $e,r,r^2$ and the odd letters are $s,rs,r^2s$. (B0) confirms that this convention reproduces Pandya's transposed identities literally.
- $\Gamma$ is the transpose, in the computational basis, of replica 3 at every site.
- $\kappa(\Omega)=\bar\Omega$ is entrywise complex conjugation.

**Relaxation $\mathsf R$.** $\mathsf R$ is the set of $\Omega\in B(\mathcal H^{\otimes 3})$ such that:

- **(R0)** $\operatorname{Tr}\Omega=1$.
- **(R1)** *Replica symmetry:* $P_\pi\Omega=\Omega=\Omega P_\pi$ for all $\pi\in S_3$.
- **(R2)** *Degree-six lift of flatness:* for every replica $r$ and every $A\subseteq[8]$ with $|A|\le4$,
  $$\operatorname{Tr}_{A^c_r}\Omega=\tfrac{1}{4^{|A|}}I_{A_r}\otimes\operatorname{Tr}_r\Omega,$$
  where $A^c_r$ denotes the sites $A^c$ of replica $r$.
- **(R3)** $\Omega\succeq0$.
- **(R4)** $\Omega^\Gamma\succeq0$.

**(R2) is exactly the multiplier lift.** Testing (R2) against $X_{A_r}\otimes Y$, with $Y$ an arbitrary operator on the other two replicas, gives
$$\operatorname{Tr}\bigl(\Omega\,[(X_A-4^{-|A|}\operatorname{Tr}X_A)\otimes I]_r\otimes Y\bigr)=0.$$
This is the linearization of the flatness equation $\langle\psi|X_A|\psi\rangle-4^{-|A|}\operatorname{Tr}(X_A)\langle\psi|\psi\rangle=0$, which has bidegree $(1,1)$, multiplied by the bidegree-$(2,2)$ polynomial $\langle\psi^{\otimes2}|Y|\psi^{\otimes2}\rangle$. Every bidegree-$(2,2)$ polynomial has this form. **[proved]**

**Soundness.** If $\psi$ is a unit AME(8,4) vector and $\rho=|\psi\rangle\langle\psi|$, then $\rho^{\otimes3}\in\mathsf R$:
- (R1) holds because $P_\pi\psi^{\otimes3}=\psi^{\otimes3}$.
- (R2) holds because $\operatorname{Tr}_{A^c_r}\rho^{\otimes3}=\rho_A\otimes\rho^{\otimes2}$.
- (R4) holds because $(\rho^{\otimes3})^\Gamma=\rho\otimes\rho\otimes\bar\rho$.

**[proved]**

**Theorem (L2).** Let $V$ be the set of $\Omega$ that are Hermitian, satisfy (R1), and are invariant under site permutations, local (Clifford or unitary) conjugation $U^{\otimes3}$ at each site, and $\kappa$.

**(a)** $\mathsf R\neq\emptyset$ if and only if $\mathsf R\cap V\neq\emptyset$. More precisely, there is a linear idempotent averaging map $\mathcal A$ with $\mathcal A(\mathsf R)=\mathsf R\cap V$. Consequently every Farkas-type separator for $\mathsf R$ may be taken invariant. **[proved]**

**(b)** $V$ is a real vector space of dimension **57**. Its coordinates are the averaged permutation moments $F_\eta=4^8\operatorname{Tr}(\Omega W_g)$, $g\in\eta$, where $\eta$ ranges over the 57 orbits of multiplicity vectors under Pandya's order-72 group. For $\Omega\in V$, every linear functional $\operatorname{Tr}(\Omega Q)$ is a linear function of $F$. In particular this covers all averaged cubic Pauli correlators and all degree-3 trace products of reductions, so they introduce no further variables. **[proved; counts also computer-assisted exact]**

**(c)** On $V$, (R0)+(R2) hold if and only if $F_\eta=4^{8-k-\min(h,8-h)}$ on the **54** orbits listed in `l2_reduction_check.out`. Here $k$ and $h$ are Pandya's Lemma-1 quantities, defined in §5. There is no constraint on the remaining **3** orbits $(0,0,0\,|\,2,3,3)$, $(0,1,1\,|\,2,2,2)$ and $(1,1,1\,|\,1,2,2)$. **[proved; consistency also computer-assisted exact]**

**(d)** (Additional to the literal statement.) For $\Omega\in V$:
- (R3) is equivalent to positive semidefiniteness of all of Pandya's ordinary Appendix-A matrices at $(n,d)=(8,4)$.
- (R4) is equivalent to positive semidefiniteness of all of the transposed ones.

So $\mathsf R\neq\emptyset$ if and only if some $(F_1,F_2,F_3)\in\mathbb R^3$ makes all of these matrices PSD, with the 54 fixed values inserted. **[proved, with local identities computer-assisted exact]**

---

## 1. Copy deletion

**Lemma 1.1.** Let $\pi\in S_3$ and let $r$ be a replica.
- If $\pi(r)=r$, then $\operatorname{Tr}_rP(\pi)=d\,P(\pi|_{\{1,2,3\}\setminus r})$.
- Otherwise, $\operatorname{Tr}_rP(\pi)=P(\tilde\pi)$, where $\tilde\pi$ agrees with $\pi$ off $a:=\pi^{-1}(r)$ and $\tilde\pi(a)=\pi(r)$.

In particular, for $r=3$: $e,s$ fix copy 3; $r,r^2$ delete to the swap; $rs,r^2s$ delete to the identity. **[proved; (C1) checks every case for $d=2,3,4$]**

*Proof.* We have $\langle x|P(\pi)|y\rangle=\prod_j\delta(x_{\pi(j)},y_j)$. Put $x_r=y_r=z$ and sum over $z$.
- If $\pi(r)=r$, the factor $\delta(z,z)$ sums to $d$.
- Otherwise $z$ occurs only in $\delta(z,y_a)\,\delta(x_{\pi(r)},z)$, which sums to $\delta(x_{\pi(r)},y_a)$. This is the factor of $P(\tilde\pi)$ at $a$. ∎

## 2. Local commutant: Clifford equals unitary

Let $\mathcal C\subset U(4)$ be the closure of the group generated by $H\otimes I$, $I\otimes H$, $S\otimes I$, $I\otimes S$ and CNOT (the two-qubit Clifford group). Let $A_{\rm loc}=\operatorname{span}\{P(\pi)\}$.

**Lemma 2.1.** $\{X:[C^{\otimes3},X]=0\ \forall C\in\mathcal C\}=A_{\rm loc}$. This also equals the $U(4)$ commutant. Moreover $\dim A_{\rm loc}=6$, and $\pi\mapsto P(\pi)$ extends to a $*$-isomorphism $\mathbb C[S_3]\cong A_{\rm loc}$. **[proved; uses (C5) and (C6), computer-assisted exact; cf. Zhu, PRA 96, 062336 (2017) and Webb, QIC 16, 1379 (2016): multiqubit Cliffords form a unitary 3-design]**

*Proof.*

1. **Independence of the six permutations.** The Gram matrix $\operatorname{Tr}(P(g)^\dagger P(h))=4^{\#\mathrm{cyc}(g^{-1}h)}$ has determinant $120\cdot24\cdot60^4\neq0$ (C5). So the six $P(\pi)$ are linearly independent, and the $*$-homomorphism $\mathbb C[S_3]\to A_{\rm loc}$ is injective.

2. **The permutations commute with $C^{\otimes3}$.** Hence $A_{\rm loc}$ lies inside the Clifford commutant.

3. **Reduction by the Pauli subgroup.** Use Hermitian Pauli labels $a\in\mathbb F_2^4$ with symplectic form $[\cdot,\cdot]$. Then $P_vP_aP_v^\dagger=(-1)^{[v,a]}P_a$ (C6). The Paulis lie in $\mathcal C$ because $Z=S^2$ and $X=HZH$.
   - Expand a commutant element as $X=\sum x_{abc}P_a\otimes P_b\otimes P_c$, which is a basis expansion.
   - Invariance under $P_v^{\otimes 3}$ forces $x_{abc}=0$ unless $a+b+c=0$, because the form is nondegenerate.
   - So $X=\sum_{a,b}x_{ab}B_{ab}$ with $B_{ab}=P_a\otimes P_b\otimes P_{a+b}$.

4. **Action of the Clifford group on the $B_{ab}$.** The set of unitaries $C$ with $CP_aC^\dagger\in\{\pm P_b\}$ for all $a$ is a closed group. By (C6) it contains the generators, so it contains $\mathcal C$.
   - For such $C$ the label map $\sigma_C$ is linear, since conjugation respects products.
   - Hence $C^{\otimes3}B_{ab}C^{\dagger\otimes3}=\pm B_{\sigma_Ca,\sigma_Cb}$.
   - Invariance gives $x_{\sigma a,\sigma b}=\pm x_{ab}$. So $x$ is determined by one value per orbit of $\{\sigma_C\}$ on label pairs.
   - The generators' label maps generate a group of order $720=|\mathrm{Sp}(4,2)|$, with exactly 6 orbits on pairs (C6).
   - Therefore the commutant has dimension $\le6$, and it equals $A_{\rm loc}$. The same bound holds for $U(4)\supseteq\mathcal C$. ∎

**Twirl.** Let $\mathcal T(\Omega)=\int_{\mathcal C^8}\bigl(\bigotimes_iC_i^{\otimes3}\bigr)\Omega\bigl(\cdot\bigr)^\dagger\,dC$ (Haar measure). This is a tensor product of the local twirls. Each local twirl is the Hilbert–Schmidt orthogonal projection onto the local commutant. Hence
$$\operatorname{im}\mathcal T=A:=A_{\rm loc}^{\otimes8}=\operatorname{span}\{W_g\},$$
and the $W_g$ are linearly independent, so $\dim A=6^8$. This is identical to the $U(4)^8$ twirl. **[proved]**

## 3. Averaging (part a)

**Lemma 3.1.** $\mathsf R$ is convex. It is invariant under:
- (i) $\Omega\mapsto U\Omega U^\dagger$ with $U=\bigotimes_iU_i^{\otimes3}$, $U_i\in U(4)$;
- (ii) site permutations $\Pi_\sigma=(P^{\rm site}_\sigma)^{\otimes3}$, $\sigma\in S_8$;
- (iii) $\kappa$.

**[proved]**

*Proof.* The constraints (R0), (R1) and (R3) are clearly preserved in all three cases.

- **(R2) under (i).** Since $U$ is a product over replicas and sites,
  $$\operatorname{Tr}_{A^c_r}(U\Omega U^\dagger)=U'(\operatorname{Tr}_{A^c_r}\Omega)U'^\dagger,$$
  where $U'$ is the restriction to the surviving factors. Also $U_A(I/4^{|A|})U_A^\dagger=I/4^{|A|}$, and $\operatorname{Tr}_r(U\Omega U^\dagger)=U''(\operatorname{Tr}_r\Omega)U''^\dagger$.
- **(R2) under (ii).** $\sigma$ maps the $A$-equation to the $\sigma(A)$-equation.
- **(R2) under (iii).** Partial traces commute with $\kappa$.
- **(R4) under (i).** We have $\bigl((B_1\otimes B_2)X(B_1'\otimes B_2')\bigr)^{T_2}=(B_1\otimes B_2'^{\,T})X^{T_2}(B_1'\otimes B_2^T)$. Applied here this gives $(U\Omega U^\dagger)^\Gamma=\tilde U\Omega^\Gamma\tilde U^\dagger$ with $\tilde U=\bigotimes_i U_i\otimes U_i\otimes\bar U_i$, which is unitary.
- **(R4) under (ii).** $\Pi_\sigma$ is a real permutation and commutes with $\Gamma$.
- **(R4) under (iii).** $(\bar\Omega)^\Gamma=\overline{\Omega^\Gamma}$, and the complex conjugate of a PSD matrix is PSD. ∎

**Corollary 3.2.** Let $\mathcal A=\tfrac12(1+\kappa)\circ\tfrac1{8!}\sum_\sigma\operatorname{Ad}_{\Pi_\sigma}\circ\mathcal T$.
- $\mathcal A$ is linear and idempotent, and it maps $\mathsf R$ into $\mathsf R$.
- Its fixed points within $\mathsf R$ are exactly $\mathsf R\cap V$. Hermiticity and (R1) already hold on $\mathsf R$.
- Hence $\mathcal A(\mathsf R)=\mathsf R\cap V$.
- For any linear $f$ with $f\circ\mathcal A=f$, $\inf_{\mathsf R}f=\inf_{\mathsf R\cap V}f$.

**[proved]**

## 4. The 57 coordinates (part b)

**Lemma 4.1 (moment dictionary).** The map $\mu:A\to\mathbb C^{S_3^8}$, $\mu_\Omega(g)=\operatorname{Tr}(\Omega W_g)$, is a linear bijection. For $\Omega\in A$ and all $g,\pi,\sigma$:

| condition on $\Omega$ | equivalent condition on $\mu$ |
| --- | --- |
| $\Pi_\sigma$-invariance | $\mu(g\circ\sigma)=\mu(g)$ |
| $\Omega P_\pi=\Omega$ | $\mu(\pi g)=\mu(g)$ |
| $P_\pi\Omega=\Omega$ | $\mu(g\pi)=\mu(g)$ |
| $\Omega=\Omega^\dagger$ | $\mu(g^{-1})=\overline{\mu(g)}$ |
| $\Omega=\bar\Omega$ | $\mu$ real |

**[proved]**

*Proof.*
- **Bijection.** $A$ is a $*$-algebra. If $\mu_\Omega=0$, then $\operatorname{Tr}(\Omega\Omega^\dagger)=0$ because $\Omega^\dagger\in A$. Injectivity together with equal dimensions $6^8$ gives bijectivity.
- **The table.** Each operation maps $A$ into $A$, and it transforms the moments as follows:
  - $\operatorname{Tr}(\Omega P_\pi W_g)=\mu(\pi g)$, because $P_\pi W_g=W_{\pi g}$ sitewise.
  - $\operatorname{Tr}(P_\pi\Omega W_g)=\mu(g\pi)$.
  - $\operatorname{Tr}(\Omega^\dagger W_g)=\overline{\operatorname{Tr}(W_g^\dagger\Omega)}=\overline{\mu(g^{-1})}$.
  - $\operatorname{Tr}(\bar\Omega W_g)=\overline{\mu(g)}$, because $W_g$ is real.

  By injectivity, each invariance of $\Omega$ is equivalent to the stated identity. ∎

**Lemma 4.2 (the group).** The maps $g\mapsto\pi g$, $g\mapsto g\sigma^{-1}$ and $g\mapsto g^{-1}$ on $S_3$ generate a group of order 72. Its action on the six letters is $S_3\wr\mathbb Z_2$: it permutes the even letters and the odd letters independently, and it exchanges the two classes. **[proved; (C2)]**

*Proof.*
- **Left and right multiplications give 36 distinct maps.** Suppose $\pi g\sigma^{-1}=g$ for all $g$. Taking $g=e$ gives $\pi=\sigma$. Then $\pi$ is central, so $\pi=e$.
- **Inversion is not among them.** It would have to be a conjugation, since it fixes $e$. But inversion fixes all three transpositions and swaps $r\leftrightarrow r^2$. A conjugation fixing all transpositions is trivial, because the center of $S_3$ is trivial.
- **Order 72.** $\iota L_\pi R_\sigma\iota=L_\sigma R_\pi$, so the group is $(L\times R)\rtimes\langle\iota\rangle$, of order 72.
- **Contained in $S_3\wr\mathbb Z_2$.** Every generator preserves or exchanges the parity classes, so the group lies in $S_3\wr\mathbb Z_2$, which also has order 72. The two are therefore equal.
- **Explicit generators.** Conjugation by $r$ is a 3-cycle on the odd letters. $L_r$ is a 3-cycle on both classes. Inversion is the transposition $r\leftrightarrow r^2$ of the evens. $\iota\circ\operatorname{conj}_s$ is the transposition $rs\leftrightarrow r^2s$ of the odds. $L_s$ exchanges the two classes. ∎

**Proof of (b).** By Corollary 3.2 and Lemma 4.1, $\Omega\in V$ if and only if $\Omega\in A$ and $\mu_\Omega$ is real and constant on the orbits of the group generated by $S_8$ and Lemma 4.2. Hermiticity together with realness gives $\mu(g^{-1})=\mu(g)$.

- **Orbits on words become orbits on multiplicity vectors.** The $S_8$-orbits of words are the multiplicity vectors $m\in\mathbb N^6$ with $|m|=8$. There are $\binom{13}5=1287$ of them. The letter maps commute with site permutations. Hence the orbits of the combined group on words correspond to the $S_3\wr\mathbb Z_2$-orbits on multiplicity vectors.
- **Counting orbits.** Those orbits are unordered pairs $\{\alpha,\beta\}$ of partitions into at most 3 parts with $|\alpha|+|\beta|=8$. With $p_3=(1,1,2,3,4,5,7,8,10)$ for $j=0,\dots,8$, the count is
  $$1\cdot10+1\cdot8+2\cdot7+3\cdot5+\tbinom{4+1}{2}=10+8+14+15+10=57.$$
- **Dimension.** Conversely, every real orbit-constant $\mu$ is realised by $\Omega=\sum_gc_gW_g$ with $c=G^{-1}\mu$, where $G=G_{\rm loc}^{\otimes8}$ is real and invertible. By Lemma 4.1 this $\Omega$ lies in $V$. So $\dim_{\mathbb R}V=57$.
- **Every functional is a function of $F$.** For any $Q$ and $\Omega\in V$, $\operatorname{Tr}(\Omega Q)=\operatorname{Tr}(\Omega\,\mathcal A^*(Q))$ with $\mathcal A^*(Q)\in A$, which is a combination of the $W_g$. This covers cubic Pauli correlators $\operatorname{Tr}(\Omega\,P_{\mathbf a}\otimes P_{\mathbf b}\otimes P_{\mathbf c})$: no averaged cubic Pauli contraction is a new variable.
- **Normalization.** $F_\eta=4^8\mu$ on $\eta$ is Pandya's $d^n\mathcal L$.
- **Check.** (C3) recomputes 57 by brute force. It also reproduces Pandya's 448 orbits at $n=15$ and the baseline's 26 at $n=6$. ∎

**[proved; (C2) and (C3) computer-assisted exact]**

## 5. Flatness fixes exactly 54 (part c)

For a word or multiplicity vector and a replica $r$, define:
- $k_r$ = the number of sites whose letter moves $r$;
- $h_r$ = the number of sites whose $r$-deleted letter is a swap.

For $r=3$, $k_3=8-m_e-m_s$ and $h_3=m_r+m_{r^2}+m_s$, by Lemma 1.1.

**Lemma 5.1.** For $\Omega\in A$, (R2) holds if and only if, for every $r$ and every $g\in S_3^8$ with $k_r(g)\le4$,
$$(E_r)\qquad\mu(g)=4^{-k_r(g)}\,\mu(\delta_rg),$$
where $\delta_rg$ is the copy-$r$ deletion of $g$, embedded as fixing $r$. **[proved]**

*Proof.* Fix $r$ and $A$ with $|A|\le4$.

- **Both sides of (R2) lie in a $*$-algebra.** By Lemma 1.1, both sides lie in
  $$A_X=\operatorname{span}\Bigl\{\bigotimes_{i\in A}P(g_i)\otimes\bigotimes_{i\notin A}P_{(2)}(t_i)\Bigr\},$$
  where $P_{(2)}(t_i)$ acts on the two replicas other than $r$ and $t_i\in S_2$. This is a $*$-algebra, so the difference of the two sides vanishes if and only if its trace against every spanning element $Z$ vanishes.
- **Left side.** $\operatorname{Tr}(\operatorname{Tr}_{A^c_r}(\Omega)Z)=\mu(\hat g)$. Here $\hat g$ equals $g$ on $A$ and equals $t$, fixing $r$, off $A$.
- **Right side.** The trace equals $4^{-|A|}\operatorname{Tr}(\Omega\,(I_r\otimes\operatorname{Tr}_{A_r}Z))$. By Lemma 1.1, this is $4^{-|A|+f}\mu(\delta_r\hat g)$, where $f=\#\{i\in A:g_i(r)=r\}$. Since $|A|-f=k_r(\hat g)$, the equation is $(E_r)$ for $\hat g$.
- **All such $\hat g$ occur.** As $A$ ranges over sets with $|A|\le4$, $\hat g$ ranges over all words that move $r$ on at most 4 sites. ∎

**Lemma 5.2 (values).** Suppose $\Omega\in A$ satisfies (R0), (R1) and (R2). Let $g$ be a word and $r$ a replica with $k_r(g)\le4$. Then
$$\mu(g)=4^{-k_r(g)-\min(h_r(g),\,8-h_r(g))}.$$
**[proved]** This is Pandya's Lemma 1, derived here from the relaxation rather than from an actual state.

*Proof.* By $(E_r)$, $\mu(g)=4^{-k_r}\mu(\delta_rg)$. The word $\delta_rg$ is the swap of the two other replicas $a,b$ on a set $S$ with $|S|=h_r$, and the identity elsewhere.
- **If $|S|\le4$.** $(E_a)$ applied to $\delta_rg$, which moves $a$ exactly on $S$, gives $4^{-|S|}\mu(e)=4^{-|S|}$ by (R0).
- **If $|S|\ge5$.** The swap on $S$ equals $P_{(ab)}$ times the swap on $S^c$. By (R1), $\mu$ of the swap on $S$ equals $\mu$ of the swap on $S^c$, which is $4^{-(8-|S|)}$.

This is the only place where purity complementarity for $|S|>4$ enters. It comes from replica symmetry, not from an imported Schmidt argument. ∎

**Lemma 5.3 (which orbits are fixed).** An orbit $\eta$ contains a pair $(m,r)$ with $k_r(m)\le4$ if and only if
$$\max(\text{even counts})+\max(\text{odd counts})\ge4.$$
Exactly three orbits fail this condition: $(0,0,0\,|\,2,3,3)$, $(0,1,1\,|\,2,2,2)$ and $(1,1,1\,|\,1,2,2)$. **[proved; (C3)]**

*Proof.*
- **Characterisation.** For every replica, $k_r=8-m_e-m_{t_r}$, where $t_r$ is the transposition fixing $r$. So $k_r$ is 8 minus one even count and one odd count. By Lemma 4.2 any even letter and any odd letter can be moved to $e$ and $s$ simultaneously.
- **Free orbits need $p+q=3$.** Write $p$ for the maximum even count and $q$ for the maximum odd count, and suppose $p+q\le3$. Then $8=|\alpha|+|\beta|\le3p+3q\le9$, so $p+q=3$.
- **Enumeration.**
  - $(p,q)=(0,3)$ forces $\beta=(3,3,2)$.
  - $(p,q)=(1,2)$ allows $|\alpha|\le3$ and $|\beta|\le6$. This gives $(1,1,0\,|\,2,2,2)$ or $(1,1,1\,|\,2,2,1)$.
  - The cases $(2,1)$ and $(3,0)$ are their exchanges. ∎

**Lemma 5.4 (consistency).** Let $E(m,r):=k_r(m)+\min(h_r(m),8-h_r(m))$, defined when $k_r(m)\le4$. Then $E$ is constant over all such pairs $(m,r)$ in any one orbit. **[proved; also computer-assisted exact by exhaustive enumeration over all 1287 vectors × 3 replicas × 72 group elements, (C3)]**

*Proof.*
- **An AME(8,7) state exists.** Let $C$ be a doubly-extended Reed–Solomon $[8,4,5]_7$ MDS code. Such codes exist for length $q+1$ (MacWilliams–Sloane, *The Theory of Error-Correcting Codes*, Ch. 11, §5). Set $\psi=7^{-2}\sum_{c\in C}|c\rangle$. Every 4 coordinates of $C$ form an information set. So for $|A|=4$ the vector $\psi$ is a bijective correspondence $x_A\mapsto x_{A^c}$, and $\rho_A=I/7^4$. Smaller $A$ follow by partial trace. Hence $\psi$ is AME(8,7).
- **Its true moments obey Lemma 5.2 with $d=7$.** $\rho^{\otimes3}$ satisfies (R0)–(R2) with $d=7$. Lemmas 5.1–5.2 hold verbatim for any $d$. So $\mu_\psi(g)=7^{-E(m(g),r)}$ whenever $k_r\le4$.
- **Its true moments are orbit-invariant.** $\mu_\psi$ is invariant under $S_8$ and the 72-group: left and right multiplication by (R1), and inversion because these values are real.
- **Conclusion.** So $7^{-E(m,r)}=7^{-E(m',r')}$ on each orbit. Since $E$ is a $d$-independent integer, the claim follows. ∎

**Proof of (c).**
- **Necessity.** If $\Omega\in V$ satisfies (R0)–(R2), then by Lemmas 5.2–5.4 $F_\eta=4^{8-e(\eta)}$ on the 54 fixed orbits.
- **Sufficiency.** Let $\mu$ be real, orbit-constant, equal to $4^{-e(\eta)}$ on the fixed orbits, and arbitrary on the 3 free orbits. Then:
  - (R0) holds, because the identity orbit has $e=0$.
  - Every $(E_r)$ holds. If $k_r(g)\le4$, then $g$ lies in a fixed orbit with $e=k_r+\min(h_r,8-h_r)$ by Lemma 5.4. And $\delta_rg$ has $k_r=0$ and the same $h_r$, so it is fixed with exponent $\min(h_r,8-h_r)$. Hence $\mu(g)=4^{-k_r}\mu(\delta_rg)$.

  By Lemma 5.1 the corresponding $\Omega\in V$ satisfies (R2).
- **Conclusion.** (R0)–(R2) restricted to $V$ are exactly the 54 equalities. They are consistent and leave the 3 coordinates unconstrained.
- **Explicit values.** The 54 values, in the plan's canonical sextuples, are printed in `l2_reduction_check.out`. They agree with the formula `fixed_exponent` of `../check_baseline.py`, (C4). ∎

**Control (computer-assisted exact; not part of the proof).** `l2_ame_controls.py` builds integer-amplitude AME(4,3), AME(5,2) and AME(6,2) states and verifies their AME property exactly. It then checks $\langle\psi^{\otimes3}|W_g|\psi^{\otimes3}\rangle=d^{-E}$ on:
- all 1296 words for AME(4,3);
- 6876 fixed words out of 7776 for AME(5,2);
- 459 fixed representatives out of 462 for AME(6,2).

All values match exactly, including every relabelled orbit element.

## 6. Positivity in the 57 coordinates (part d)

**Ordinary family.** $A=A_{\rm loc}^{\otimes8}\cong\bigoplus_{\beta\in\{\mathbb 1,\mathrm{sgn},\mathrm{std}\}^8}M_{2^{t(\beta)}}$, by Lemma 2.1 and $\mathbb C[S_3]\cong\mathbb C\oplus\mathbb C\oplus M_2$.

1. **PSD is blockwise.** As an $A$-module, $\mathcal H^{\otimes3}\cong\bigoplus_\beta\rho_\beta\otimes\mathbb C^{m_\beta}$. By Schur–Weyl, $m_\beta=20^{a}4^{b}20^{t}>0$, where $20,4,20$ are the dimensions of the $U(4)$-modules $\mathrm{Sym}^3$, $\Lambda^3$ and $\mathbb S_{(2,1)}$, and $20+4+2\cdot20=64$. Hence a Hermitian $\Omega\in A$ is $\succeq0$ if and only if every $\rho_\beta(\Omega)\succeq0$.
2. **Reduction to types.** For $\Omega\in V$, blocks with the same type $(a,b,t)$ are unitarily equivalent through site permutations. The representative $\rho_\beta(\Omega)\in M_2^{\otimes t}$ commutes with permutations of its $t$ factors.
3. **Schur–Weyl for $GL_2$.** $\rho_\beta(\Omega)=\bigoplus_c B_{a,b,c}\otimes I$, where $B_{a,b,c}$ acts on $\mathrm{Sym}^{m}\otimes\det^c$ with $m=t-2c$.
4. **Support condition.** By (R1), $B=B\,\rho'(\pi)=\rho'(\pi)B$ with $\rho'=\mathrm{sgn}^{b}\cdot(\mathrm{Sym}^m\otimes\det^c)\circ\pi_{\rm std}$. On the basis $u_j$ of Pandya App. A:
   - $r$ acts as $\omega^{\pm(m-2j)}$;
   - $s$ maps $u_j$ to $(-1)^{b+c}u_{m-j}$, since $\det\pi(s)=-1=\mathrm{sgn}(s)$.

   So the fixed space is exactly Pandya's span of $u_j+(-1)^{b+c}u_{m-j}$, with $3\mid m-2j$ and the middle vector kept only if $(-1)^{b+c}=1$. Hence $B\succeq0$ if and only if its compression to this space is $\succeq0$.
5. **The tests compute these compressions.** By Schur orthogonality, with $\rho_{\rm std}=\bar\pi$:
   - $\rho(X)=(6,0,0)$ and $\rho(Y)=(0,6,0)$;
   - $\rho(M_{ij})=(0,0,3E_{ij})$.

   Therefore $v^*M^{\otimes t}v\mapsto 3^t|\bar v\rangle\langle\bar v|$. The vector $v=\text{singlet}^{\otimes c}\otimes u$ is a $GL_2$-equivariant embedding of $\mathrm{Sym}^m\otimes\det^c$, which lies in one copy of its isotypic component by Schur's lemma. So each matrix $\bigl[\mathcal L(X^aY^b\Delta^cv_j^*M^{\otimes m}v_k)\bigr]$ is a positive multiple of a compression of $B_{a,b,c}$ in the basis $v_j$.
6. **Real entries.** By Pandya's $\sigma_x$ argument these polynomials have real coefficients, so for real $\Omega$ the real part $\mathcal L$ is the full trace.

Hence (R3) on $V$ is equivalent to the ordinary Appendix-A matrices being PSD. **[proved]**

**Transposed family.**
1. **The transposed local algebra.** $A_{\rm loc}^\Gamma$ is the commutant of $U\otimes U\otimes\bar U$; this follows from the Lemma 3.1 identity. Its dimension is 6.
2. **Its module structure.** $V_\pm$ embed two copies of $\mathbb C^4$, in the $\pm1$ eigenspaces of $s$, of dimensions 40 and 24. A commutant of dimension 6 forces the decomposition $W_{36}\oplus W_{20}\oplus(\mathbb C^4\otimes\mathbb C^2)$, with $W_{36}$ and $W_{20}$ irreducible. A third copy of $\mathbb C^4$, or any extra splitting, would push the dimension above 6.
3. **Block images (B0).** The following identities are verified exactly at $d=4$ (B0):
   - $\Gamma(X')=2(d+1)\cdot$ the projector onto $W_{36}$, of rank 36;
   - $\Gamma(Y')=2(d-1)\cdot$ the projector onto $W_{20}$, of rank 20;
   - $\Gamma(M')_{ij}\mapsto D_iD_jE_{ij}$ with $D=(\sqrt{10},-\sqrt6)$, in the frame $V_\pm/\sqrt{2(d\pm1)}$;
   - $s\mapsto(1,-1,\sigma_z)$.
4. **PSD is blockwise.** $\Omega^\Gamma\in(A_{\rm loc}^\Gamma)^{\otimes8}$, the multiplicities $36^a20^b4^t$ are positive, $\Omega^\Gamma$ is $S_8$-invariant, and $\Omega^\Gamma=P_{(12)}\Omega^\Gamma=\Omega^\Gamma P_{(12)}$ because $P_{(12)}$ commutes with $\Gamma$. Steps 1–3 of the ordinary argument apply verbatim.
5. **Support condition.** The $P_{(12)}$-fixed space in $\mathrm{Sym}^m\otimes\det^c$ is spanned by the $u_j$ with $(-1)^{b+c+j}=1$. This is Pandya's transposed space.
6. **The tests compute these compressions.** The test vectors are carried by $D^{\otimes t}$, which is a $GL_2$ element. So the transposed Appendix-A matrices are positive diagonal congruences of these compressions, via $\operatorname{Tr}(\Omega Q)=\operatorname{Tr}(\Omega^\Gamma Q^\Gamma)$.

Hence (R4) on $V$ is equivalent to the transposed matrices being PSD. **[proved; local identities computer-assisted exact (B0)]**

**Cross-check (computer-assisted exact, (B1)–(B3)).** At $(8,4)$ the ordinary family has 51 nonempty blocks of total dimension 54.
- $\sum\dim(\dim+1)/2=57=\dim V$.
- The linear map from $F\in\mathbb Q^{57}$ to all ordinary upper-triangular entries has exact rank 57.

So the ordinary blocks parametrise $V$ bijectively, as part (d) predicts. The transposed family has 83 blocks of total dimension 149, and its entry map also has rank 57. These counts match `../check_baseline.out`.

## 7. Scope and caveats

- **What "fixed" means.** "Fixed" refers to the linear constraints (R0)–(R2). The three remaining coordinates are unconstrained by them and are restricted only by (R3) and (R4). I make no claim about the dimension of the PSD-feasible set in $\mathbb R^3$. The plan's L3 reports a common feasible rational point, which `../check_baseline.py` checks; it was not re-audited here.
- **Scope of the relaxation.** This is the stated linearized relaxation. It says nothing about which feasible points come from pure states. Polynomial consequences beyond these lifts, such as four-copy constraints or other Γ's, are not included. Lifts using other transposition patterns (copies 1 or 2) are equivalent to (R4) under (R1); partial transposes of non-whole replicas are not in scope.
- **The group used.** Clifford and unitary twirls coincide on three copies (Lemma 2.1). So "$S_8\times$ local Clifford averaging" gives exactly the 57 coordinates.
- **What would be needed for a disproof.** Nothing here excludes AME(8,4). A root disproof would require a separator for $\mathsf R$, and by (d) that reduces to a 3-variable SDP built from Pandya's matrices.

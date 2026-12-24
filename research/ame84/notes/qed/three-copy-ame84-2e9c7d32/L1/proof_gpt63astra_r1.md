# L1 — Three-copy positivity and exact controls

**Proved, with computer-assisted exact arithmetic for the finite checks.** The two families are necessary for a common pure-state moment functional. The 16-row certificate gives $-775168/729$ for AME$(15,3)$. The actual states specified below for $(4,3),(6,4),(8,5)$ pass both families, including all the Appendix A matrices. This calibration does not decide AME$(8,4)$ or C3. No numerical inference is used.

**Source.** P. Pandya, *Absolutely maximally entangled states of fifteen qutrits do not exist*, [arXiv:2612.37243v1](https://arxiv.org/abs/2612.37243v1), 22 December 2026, §§2.1, 3.1–3.3, Lemma 1, Appendix A, Eq. (5), and Appendix B, pp. 2–4, 6–8. The parent directory contains the downloaded [abstract](../pandya-2612.37243v1-abs.html), [HTML](../pandya-2612.37243v1.html), [PDF](../pandya-2612.37243v1.pdf), and [ancillary ZIP](https://arxiv.org/src/2612.37243v1/anc/ame15-3-v2-verification.zip); only `witness15.json` is read from the ZIP here, as data. The endpoint argument in Appendix C is not needed.

## 1. One functional and its fixed entries — proved

Let $\rho=|\psi\rangle\langle\psi|$ for a unit vector on $n$ sites of dimension $d\ge2$. Group the three replicas by site. A letter $g\in S_3$ acts by $|i_1i_2i_3\rangle\mapsto |i_{g^{-1}(1)}i_{g^{-1}(2)}i_{g^{-1}(3)}\rangle$. Write the letters in order

$$
(e,r,r^2,s,rs,r^2s),\qquad r=(123),\quad s=(12).
$$

Let $\mathcal A$ average conjugation by all site permutations (applied to the three replicas together). Define the complex-linear functional

$$
L(Q)=\operatorname{Tr}\bigl(\sigma\,\mathcal A(Q)\bigr),\qquad
\sigma=\tfrac12(\rho^{\otimes3}+\bar\rho^{\otimes3}).
$$

For a tensor word of letters this is the averaged real part of its expectation, since the letters have real entries. A commutative monomial denotes a tensor product on **distinct** sites evaluated after averaging; no multiplication of letters on the same site is intended. This convention is valid by linearity and the invariance of $\mathcal A$ under reordering the assignments. It does not assume a site-symmetric vector.

Multiplying every letter on the left or on the right by the same replica permutation preserves the expectation: the three kets and the three bras are separately identical. Inverting all letters conjugates the expectation and preserves its real part. The left-right action has order 36 (kernel given by the trivial center), and inversion normalizes it but is not in it: otherwise, fixing $e$, it would be conjugation, whereas inversion is not a homomorphism of the nonabelian group. These 72 operations preserve or exchange the parity triples and hence exhaust $(3!)^2\,2$ such permutations. Thus an orbit is a pair of sorted triples, themselves unordered.

Write the sorted counts as $(x,y,z;u,v,w)$, arranging the largest counts $z,w$ at $e,s$ by this symmetry. Put $k=n-z-w$ and $h=x+y+w$. If $k\le\lfloor n/2\rfloor$ and $\psi$ is AME, then

$$
L=d^{-k-\min(h,n-h)}. \tag{1}
$$

Indeed, replica three is touched on just $k$ sites, with reduction $I/d^k$ there. After tracing out this factor, $r,r^2$ give swaps on the remaining two replicas and $rs,r^2s$ give identities, by summing the matching third input and output index. The untouched $e,s$ remain identity and swap. There are $h$ swaps; their product has expectation $\operatorname{Tr}(\rho_H^2)$ on their support $H$, by contraction of the two copies. AME and the equality of nonzero Schmidt spectra on opposite sides give $d^{-\min(h,n-h)}$. The same argument applies to the conjugate vector. This proves (1) before averaging for each suitably relabelled assignment. “Free” below only means not fixed by this deletion.

## 2. The two positivity families — proved

Let $\Gamma$ transpose the **whole third replica** in the product basis. This map is self-adjoint for the trace pairing (check matrix units), commutes with $\mathcal A$, and

$$
\Gamma\sigma=\tfrac12(\rho\otimes\rho\otimes\bar\rho+
                      \bar\rho\otimes\bar\rho\otimes\rho)\succeq0 .
$$

Consequently $L(Q)\ge0$ if either $Q\succeq0$ or $\Gamma Q\succeq0$: in the latter case evaluate $\mathcal A(\Gamma Q)$ against $\Gamma\sigma$. A trace of two PSD factors is nonnegative by inserting the positive square root of one factor. This is not a claim that partial transpose preserves arbitrary PSD operators. Both tests evaluate the **same** $L$.

**Ordinary local operators.** Use $\omega=e^{2\pi i/3}$, $\pi(r)=\operatorname{diag}(\omega,\bar\omega)$ and $\pi(s)=\begin{pmatrix}0&1\\1&0\end{pmatrix}$. These satisfy $r^3=s^2=e,\ srs=r^{-1}$ and are unitary. Define

$$
X=\sum_g g,\qquad Y=\sum_g\operatorname{sgn}(g)g,\qquad
M=\begin{pmatrix}A&B\\C&D\end{pmatrix}=\sum_g\pi(g)\otimes g.
$$

Each sum is Hermitian by inversion and squares to six times itself by counting factorizations in the group, so is PSD. The first tensor factor of $M$ is an auxiliary qubit.

**Transposed local operators.** In the stated letter order let the following rows be $X',Y',A',B',C',D'$ **before** transposition, with $M'$ arranged like $M$:

$$
\begin{pmatrix}
d+1&-1&-1&d+1&-1&-1\\
d-1&1&1&1-d&-1&-1\\
0&1&1&0&1&1\\
0&-1&1&0&1&-1\\
0&1&-1&0&1&-1\\
0&-1&-1&0&1&1
\end{pmatrix}.
$$

Set $V|a\rangle=\sum_b|abb\rangle$, $W=sV$, $V_\pm=V\pm W$. Transposition fixes $e,s$ and sends $(r,r^2,rs,r^2s)$ to $(WV^\dagger,VW^\dagger,WW^\dagger,VV^\dagger)$. For instance $|cab\rangle\langle abc|$ becomes $|cac\rangle\langle abb|$ in the sum for $r$; adjunction gives $r^2$, and the two transpositions $(13),(23)$ become the unnormalized entangled projectors on the indicated pairs. Substitution yields

$$
\Gamma M'=\binom{V_+}{-V_-}\begin{pmatrix}V_+^\dagger&-V_-^\dagger\end{pmatrix},\qquad
\Gamma X'=(d+1)(I+s)-V_+V_+^\dagger,\quad
\Gamma Y'=(d-1)(I-s)-V_-V_-^\dagger .
$$

The first is PSD. Since $V^\dagger V=W^\dagger W=dI$ and $V^\dagger W=W^\dagger V=I$ by the basis formulas, $V_\pm^\dagger V_\pm=2(d\pm1)I$. Also $sV_\pm=\pm V_\pm$. Therefore the two remaining operators are $2(d\pm1)$ times the projections onto the respective swap eigenspaces minus the projections onto the contained ranges of $V_\pm$ (the scalar multiplies the difference). These are PSD.

**Contractions.** Compressing two $M$ factors on their auxiliaries against $(|01\rangle-|10\rangle)/\sqrt2$ gives

$$
\tfrac12(A\otimes D+D\otimes A-B\otimes C-C\otimes B),
$$

denoted $\Delta=AD-BC$ in averaged notation. The primed convention is identical. Disjoint tensor products and compression by any auxiliary vector preserve PSD, and $\Gamma$ acts site by site, commuting with these auxiliary compressions. For $a+b+2c+m=n$ and $a,b,c,m\ge0$ integers, we obtain

$$
L\left(X^aY^b\Delta^c\,v^\dagger M^{\otimes m}v\right)\ge0,\qquad
L\left((X')^a(Y')^b(\Delta')^c\,v^\dagger (M')^{\otimes m}v\right)\ge0. \tag{2}
$$

In particular these hold throughout the real spaces of Appendix A. Write $u_j$ for the unnormalized sum of length-$m$ bit strings of weight $j$. The ordinary basis is $u_j+(-1)^{b+c}u_{m-j}$ for $0\le2j\le m$ and $3\mid m-2j$, deleting zero and using just $u_j$ for a nonzero middle vector. The primed basis is $u_j$ for $0\le j\le m$, $j\equiv b+c\bmod 2$. On the ordinary space bit flip acts by a common sign and conjugating the coefficients of $M$ amounts to bit flip on both sides, so the polynomial coefficients for all basis pairings are real. The primed coefficients are already real. Positivity of these real symmetric matrices is equivalent to (2) on the respective spans. Necessity does not require claiming completeness of these spans.

## 3. Fifteen qutrits — proved rows and computer-assisted exact evaluation

Here is the entire certificate. Each line gives $(a,b,c,m)$, the chosen $v$ in (2), and its positive multiplier. The $u_j$ refer to that row's $m$.

| Family | $(a,b,c,m)$ | $v$ | Multiplier |
|---|---|---|---:|
| ordinary | $(1,14,0,0)$ | $u_0$ | 46320 |
| ordinary | $(0,13,1,0)$ | $u_0$ | 1022336 |
| ordinary | $(1,12,0,2)$ | $u_1$ | 278096 |
| ordinary | $(0,11,1,2)$ | $u_1$ | 7364448 |
| ordinary | $(0,12,0,3)$ | $u_0+u_3$ | 755664 |
| ordinary | $(0,10,1,3)$ | $u_0-u_3$ | 26970944 |
| ordinary | $(1,10,0,4)$ | $u_2$ | 688688 |
| ordinary | $(0,9,1,4)$ | $u_2$ | 10410400 |
| ordinary | $(1,9,0,5)$ | $u_1-u_4$ | 1301300 |
| ordinary | $(0,8,1,5)$ | $u_1-u_4$ | 15327312 |
| ordinary | $(0,9,0,6)$ | $u_0-u_6$ | 25309284 |
| ordinary | $(0,7,0,8)$ | $u_1-u_7$ | 5050188 |
| transposed | $(0,3,0,12)$ | $u_1$ | 1009827 |
| transposed | $(0,1,1,12)$ | $u_0$ | 8835723 |
| transposed | $(0,2,0,13)$ | $u_0$ | 1338687 |
| transposed | $(1,0,0,14)$ | $u_0$ | 488430 |

Let $O,T$ be the corresponding sums of ordinary and primed polynomials. Two calculations verify them.

1. **Direct contractions.** The local [baseline checker](../check_baseline.py), called by the [L1 replay](replay_gpt63astra_r1.py), reads the archive rows, verifies positivity of the weights, allowed indices and degree, and expands (2). For row and column bit weights $i,j$ with $h$ common ones the contribution is

   $$
   \binom mj\binom jh\binom{m-j}{i-h}
   A^{m-i-j+h}B^{j-h}C^{i-h}D^h .
   $$

   Indeed choose the column support, the intersection, then the row-only positions. Multiply by the two vector coefficients, expand $(AD-BC)^c$ binomially, and substitute the six linear forms. The same rule holds with primes. Powers of $\omega$ are tracked modulo 3 with twice their real parts $2,-1,-1$; the factor two is removed for the reported constants. Sorting each parity triple and interchanging triples as needed collects all orbit coefficients, with **no** extra orbit factor: each monomial already evaluates to a uniform site average.

2. **Factored Appendix B, independent expansion.** `factored()` uses only integer polynomials, independently of the ZIP and the contraction routine. For a parity triple with elementary symmetric functions $f_i$, form $a=f_1^2-3f_2$, $p=2f_1^3-9f_1f_2+27f_3$, $R=p^2-2a^3$; use $b,q,H$ for the other triple. Expanding the two Fourier forms using $1+\omega+\omega^2=0$ gives $(a,p,R)=(AD,A^3+D^3,A^6+D^6)$, and similarly $(b,q,H)=(BC,B^3+C^3,B^6+C^6)$. The support count above gives middle contractions $1,2(a+b),6(a^2+4ab+b^2)$ for $m=0,2,4$. For $u_0\pm u_m$ it gives $A^m+D^m\pm(B^m+C^m)$. For $u_1-u_{m-1}$ it gives

   $$
   m\big[(A^{m-2}+D^{m-2})(a+(m-1)b)
      -(B^{m-2}+C^{m-2})(b+(m-1)a)\big].
   $$

   The primed $u_1$ gives $12(A')^{10}(A'D'+11B'C')$ at $m=12$; $u_0$ gives $(A')^m$. Substitution with the table multipliers gives exactly the factorizations expanded in the script. Monomial exponents are packed in base 16, with no carry because all intermediate total degrees are at most 15.

**Exact result.** Among 448 orbits, 377 are fixed by (1). For each remaining orbit $\lambda$ set $F_\lambda=3^{15}L_\lambda$. Exactly 34 free coefficients occur, all with $k=8$. The [output](replay_gpt63astra_r1.out) lists every nonzero pair; each pair sums to zero. With $J$ the ordinary free contribution, both calculations give

$$
3^{15}L(O)=-162437100831360+J,\qquad
3^{15}L(T)=162421843199616-J.
$$

Adding the positive tests would require

$$
0\le L(O+T)=\frac{-15257631744}{3^{15}}=-\frac{775168}{729}<0.
$$

This reproduces Pandya's Theorem 1 with the paper's normalization.

## 4. Explicit states and their common moments — proved constructions, computer-assisted exact checks

The states use the parameters in the [earlier control output](../check_negative_controls.out). The new replay checks them by direct enumeration of the code projections and by Leibniz determinants for the graph, not via the earlier rank routine. It then computes the previously free entries from the states themselves, not from a solver trial.

**Linear codes.** For $d=3,k=2$ and $d=4,k=3$ respectively take

$$
B_3=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
B_4=\begin{pmatrix}1&1&1\\1&2&3\\1&3&2\end{pmatrix},\qquad
|\psi\rangle=d^{-k/2}\sum_{x\in\mathbb F_d^k}|x,xB_d\rangle .
$$

Use $\mathbb F_4=\mathbb F_2[t]/(t^2+t+1)$ with $2=t,3=t+1$. Distinct inputs make orthogonal words, giving unit norm. Enumerating the projections onto all 6 and 20 balanced sides, respectively, gives $d^k$ distinct words on every side. Thus each flattening is a scaled permutation with marginal $I/d^k$; smaller marginals follow by tracing. For a replica word the expectation is the fraction of triples of codewords mapping to triples of codewords. Subtracting the third input from all three commutes with the local permutations and preserves membership, so set that input to zero. The third output belongs to the code whenever the first two do, since the sum of outputs is the sum of inputs. Counting the surviving pairs therefore gives exactly $d^{2k}L$ before averaging, with $n=2k$.

**Five-level graph.** Let $\zeta=e^{2\pi i/5}$ and $Q(x)=\sum_{i<j}G_{ij}x_ix_j$ on $\mathbb F_5^8$. Use $|\psi\rangle=5^{-4}\sum_x\zeta^{Q(x)}|x\rangle$, where

$$
G=\begin{pmatrix}
0&4&0&0&4&1&4&4\\
4&0&1&4&1&3&3&0\\
0&1&0&1&2&4&1&4\\
0&4&1&0&2&2&1&0\\
4&1&2&2&0&1&3&2\\
1&3&4&2&1&0&2&2\\
4&3&1&1&3&2&0&0\\
4&0&4&0&2&2&0&0
\end{pmatrix}.
$$

The norm is one. Removing row and column phases leaves entries $5^{-4}\zeta^{x_S^TG_{S,S^c}x_{S^c}}$. All 70 choices of $|S|=4$ have nonzero cross determinant modulo five. Two distinct rows thus have inner product zero by the sum of a nontrivial additive character; their squared norms are $5^{-4}$. This proves AME.

For clarity, the graph moment evaluation does not enumerate $5^{24}$ triples. In the expectation, the exponent is the sum of the three input phases $Q$ minus the sum of the output phases. Subtracting the third input vector simultaneously from each replica leaves this difference invariant: all translation terms cancel by equality of input and output sums. After eliminating that vector there are $2n$ free variables $z_{ix}$, $x=0,1$. If $p_i(t)$ is the input selected at site $i$ in output replica $t$, the exponent is $z^TBz$, with zero within-site blocks and symmetric cross entries

$$
B_{ix,jy}=\tfrac12 G_{ij}\bigl(\mathbf1_{x=y}-
        \mathbf1_{p_i^{-1}(x)=p_j^{-1}(y)}\bigr),\qquad i\ne j .
$$

This follows by expanding each edge on the two surviving replicas; $1/2=3$ in the field. Diagonalize by congruence. If there is no nonzero diagonal but $B_{ij}\ne0$, replacing basis vector $i$ by its sum with $j$ creates pivot $2B_{ij}\ne0$; otherwise complete the square at a nonzero pivot and recurse on its Schur complement. Suppose the nonzero diagonal pivots are $a_1,\ldots,a_r$. A unit quadratic sum is $1+2\zeta+2\zeta^{-1}=\sqrt5$ (use $1+\zeta+\cdots+\zeta^4=0$ and the positive sign); for a nonsquare coefficient it is $1+2\zeta^2+2\zeta^{-2}=-\sqrt5$. Each zero direction contributes 5. With $\chi$ the quadratic character, the scaled expectation is therefore

$$
5^n\,5^{-2n}5^{2n-r}(\sqrt5)^r\prod_l\chi(a_l)
=5^{n-r/2}\prod_l\chi(a_l).
$$

The code stores the two coefficients in $\mathbb Z+\sqrt5\,\mathbb Z$ separately. It enumerates every distinct assignment for each free count tuple, checking the multinomial cardinality. For every fixed orbit it also checks one direct representative against (1).

**Exact common data.** These are $d^n L$ in the indicated sorted count coordinates. The four-qutrit case has no free coordinate.

| $(n,d)$ | Tuple | Assignments | $d^n L$ |
|---|---|---:|---:|
| $(6,4)$ | $(0,0,0;2,2,2)$ | 90 | $16$ |
| $(6,4)$ | $(1,1,1;1,1,1)$ | 720 | $1$ |
| $(8,5)$ | $(0,0,0;2,3,3)$ | 560 | $233/35$ |
| $(8,5)$ | $(0,1,1;2,2,2)$ | 5040 | $51/35$ |
| $(8,5)$ | $(1,1,1;1,2,2)$ | 10080 | $-9/35$ |

With these exact values and (1), `check_trial` builds every Appendix A real matrix by the support count in §3. It checks symmetry and performs rational Schur complements. A positive pivot gives a congruence to that pivot and the Schur complement; a zero pivot requires a zero remaining row (by the principal minors of order two), after which it can be dropped. No negative pivot or failed zero row occurred. The entries below are **number of blocks / sum of dimensions / sum of ranks**:

| Control | Ordinary | Transposed |
|---|---:|---:|
| AME$(4,3)$ | 10 / 10 / 6 | 18 / 24 / 8 |
| AME$(6,4)$ | 24 / 25 / 25 | 42 / 66 / 33 |
| AME$(8,5)$ | 51 / 54 / 54 | 83 / 149 / 82 |

This checks both the nonexclusion of the three states and the matrix implementation, including singular cases. The negative last free moment is not a negative PSD test: an individual permutation is not generally positive.

**Replay.** From this `L1` directory, with the sibling `../check_baseline.py` and archive in place:

```powershell
& 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe' -I -B -u .\replay_gpt63astra_r1.py 2>&1 | Tee-Object -FilePath .\replay_gpt63astra_r1.out
```

The saved output ends with `PASS: exact L1 certificate and all three state controls`. Both Python scripts use only the standard library and the local baseline module; no code from the ancillary archive is executed.

# L3 — A denominator-five common witness

**Proved, assuming [L2](../plan.md), with computer-assisted exact arithmetic.**
Both three-copy families admit the **same** assignment. In L2's coordinates
$F_\eta=4^8\mathcal L(W_\eta)$ it is

$$
\boxed{\left(F_{000233}, F_{011222}, F_{111122}\right)
       =\left(\frac{19}{5},\frac{13}{5},\frac{1}{5}\right).}
$$

The digits are the six counts, not site labels. Sort each parity triple increasingly, then order the two triples by (sum, lexicographic order). For all other canonical counts $\eta=(x,y,z,u,v,w)$ put

$$
F_\eta=4^{z+w-\min(h,8-h)},\qquad h=x+y+w .
$$

Indeed these 54 cases have $z+w\ge4$, so this is precisely the copy-deletion rule of L2. The identity has $F=4^8$, as required for normalization. These are formal moments, **not** an AME state or a claim that the moments are realizable.

## Certificate and proof

**Proved (construction).** Use P. Pandya, [arXiv:2612.37243v1](https://arxiv.org/abs/2612.37243v1), §3.1, Lemma 1, and Appendix A, Eq. (5) and “Matrix tests used in the comparisons.” Write $M=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$ and $\Delta=AD-BC$ in the site-averaged polynomial notation (each factor occupies its own site). Use the primed coefficient lists **before** transposing in the second family, since both are evaluated on the same $\mathcal L$. For all nonnegative $a,b,c,m$ with $a+b+2c+m=8$ compute

$$
H_{ij}=5\cdot4^8\,\mathcal L\!\left(
X^aY^b\Delta^c\,v_i^* M^{\otimes m}v_j\right).
$$

With $u_j$ the unnormalized sum of all $m$-bit strings of weight $j$, the basis in increasing $j$ is:

* Ordinary: $u_j+(-1)^{b+c}u_{m-j}$ for $2j<m$ and $3\mid m-2j$; also $u_{m/2}$ if $m$ and $b+c$ are both even.
* Transposed: $u_j$ for $0\le j\le m$ and $j\equiv b+c\pmod 2$.

Empty bases impose nothing. Replacing a doubled middle vector by a single one is an invertible diagonal congruence. The scaling of $H$ is positive.

**Computer-assisted exact (block expansion).** [Checker](check_gpt63astra_r1.py) and [complete integer matrices](check_gpt63astra_r1.out). Each output row gives $(a,b,c,m)$, order, rank, positive factor, and upper triangle in row order; multiply the triangle by the factor to recover $H$. No eigenvalue tolerances or diagonal shifts are used.

Here is how to reproduce the entries. For each ordered pair of bit strings $p,q$ from the two basis vectors, use their signed coefficients and the list of factors $M_{p_t q_t}$, one for each position. This is the tensor-product entry formula. Replace each singlet by the difference of two lists appending $(A,D)$ or $(B,C)$; this follows from the two equal site-averaged terms of each sign in the normalized singlet contraction. Lists can be sorted by site averaging. If $L$ has local coefficients $L_g$ in order $(e,r,r^2,s,rs,r^2s)$, evaluate recursively by

$$
E(LP,h)=\sum_g L_g E(P,h+\mathbf e_g),\qquad
E(1,h)=5F_{\operatorname{canon}(h)} .
$$

Here the second argument is a histogram starting at zero, and the base case is reached after eight sites. This is just linearity, with **no** additional multinomial factor. The code stores the base case first as affine coefficients in $(1,F_{000233},F_{011222},F_{111122})$, then takes the dot product with $(5,19,13,1)$. It checks all applicable choices of deletion counts for consistency. Ordinary coefficients use $\pi(r^k s^f)=\operatorname{diag}(\omega^k,\omega^{-k})\sigma_x^f$, with arithmetic in $\mathbb Z[\omega]$ via $\omega^2=-1-\omega$. The checker verifies reality and symmetry of every affine matrix before substitution.

**Computer-assisted exact (square decompositions).** The checker tests the following descriptions entry by entry on the resulting matrices:

| Type of $H$ | Ordinary | Transposed |
|---|---:|---:|
| Zero, any order | 0 | 16 |
| Positive scalar | 48 | 36 |
| Order two, both diagonal entries strictly greater than the absolute off-diagonal | 3 | 12 |
| Order three, zero row sums and strictly negative off-diagonals | 0 | 3 |
| Positive integer multiple of $v_kv_k^{\mathsf T}$, orders $k=2,3,4,5$ respectively | 0 | 8, 5, 2, 1 |
| **Total** | **51** | **83** |

Here $v_2=(1,-1)$, $v_3=(1,-2,1)$, $v_4=(1,-3,3,-1)$ and $v_5=(1475,15540,13650,2100,3)$ are column vectors, unrelated to the auxiliary basis above. For example, the transposed $(0,0,0,8)$ block is $20v_5v_5^{\mathsf T}$.

**Proved (positivity).** The order-two type is positive definite by its positive first diagonal and determinant. The order-three type has quadratic form $\sum_{i<j}(-H_{ij})|t_i-t_j|^2$ by the row sums, so it has rank two and is PSD. Outer products give positive multiples of squares. Thus every block is PSD, including the singular blocks.

**Computer-assisted exact (cross-checks).** The same checker also computes *all* nonempty principal minors by the signed permutation formula. Ordinary: 57 positive; transposed: 134 positive, 161 zero; neither has a negative minor. Separately [this replay](schur_gpt63astra_r1.py) passes just the four integers `5 19 13 1` to the project's [independent expansion](../check_baseline.py), which counts pairs by intersection size instead of iterating bit strings. Its [output](schur_gpt63astra_r1.out) confirms total ranks 54 of 54 and 82 of 149. That check eliminates a positive pivot by Schur complement (an invertible congruence splitting off the pivot), and removes a zero pivot only after checking the entire remaining pivot row vanishes.

## Consequence and scope

**Proved.** Any purported separator is a nonnegative sum of quadratic-form tests plus arbitrary multiples of the imposed affine equalities. At this assignment the former are nonnegative and the latter vanish, so the sum cannot be a strictly negative constant. The argument includes arbitrary PSD matrix multipliers by their rank-one decompositions. It does not require strong duality. By L2 this covers the stated unrestricted averaged lift, not additional twisted-sector constraints or higher-copy tests.

**Provenance and replay.** Pandya §5 reports ququart feasibility. The [ancillary archive](https://arxiv.org/src/2612.37243v1/anc/ame15-3-v2-verification.zip), `scan/c8_4.trial`, supplies a different rational point. The checker reads its integers as data only, verifies it, and searches the adjacent grid corners at successively finer denominators to obtain the smaller witness above. No part of the proof requires the search to be exhaustive. Run from this `L3` directory:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B -S .\check_gpt63astra_r1.py > .\check_gpt63astra_r1.out
& $py -B -S .\schur_gpt63astra_r1.py > .\schur_gpt63astra_r1.out
```

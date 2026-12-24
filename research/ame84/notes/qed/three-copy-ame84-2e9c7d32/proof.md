# What the three-copy test proves for eight ququarts

**Result (24 December 2026).** Pandya's ordinary and conjugate-copy tests do **not** exclude AME(8,4). One rational assignment satisfies both families, including every matrix direction, not merely a sampled list of inequalities. In the twisted sector we prove a necessary condition on which cuts a contradiction must use, not a contradiction. **Neither existence nor nonexistence of AME(8,4) follows; C3 and `OMA.disproof of ExistsAME 8 4` remain open.**

| Question | Conclusion | Evidence |
|---|---|---|
| Does the method reproduce the fifteen-qutrit obstruction? | Yes: 16 positive rows sum to $-775168/729$ under AME flatness. Three controls with actual AME states pass. | Proved soundness; computer-assisted exact arithmetic (§§1–3). |
| What does the unrestricted ququart test constrain? | In the lift defined in (1), there are 57 real coordinates, 54 fixed, and two full matrix families on the same three unknowns. | Proved (§4). |
| Is there a separating combination? | No. All 51 ordinary and 83 transposed blocks are PSD at the printed point; the feasible set has interior in its three-coordinate affine space. | Computer-assisted exact; evaluation argument (§5). |
| Do sector constraints close the gap? | Any partial-cut proof must use one of two ten-orbit sets. An all-cut mixed **swap subtest** is feasible, but its displayed point fails an ordinary row. The joint hard sector lift was not solved. | Proved with exact finite checks (§6). |

Here **proved** means a deduction below; **computer-assisted exact** means a stated finite calculation over integers, finite fields or exact algebraic numbers with a saved checker and output (§7). No numerical result is a premise. The unrestricted primal is from Pandya's published supplement; this is a verification and a characterization of the relaxation, not the discovery of a new AME state.

## 1. One moment functional, two positivity conditions

Let $H=(\mathbb C^d)^{\otimes n}$, $\|\psi\|=1$, and $\rho=|\psi\rangle\langle\psi|$. AME means $\rho_A=I_A/d^{|A|}$ for every $|A|\le\lfloor n/2\rfloor$. For a pure state the two sides of a cut have the same nonzero Schmidt spectrum, so AME gives $\operatorname{Tr}\rho_A^2=d^{-\min(|A|,n-|A|)}$ on **every** set.

**The lift (proved necessary).** Replace $\rho^{\otimes3}$ by a Hermitian variable $\Omega$ of trace one. Let $U_\sigma$ permute the three whole replicas, and let $\Gamma$ transpose the entire third replica in the computational basis. Impose

$$
\begin{gathered}
 U_\sigma\Omega=\Omega=\Omega U_\sigma\quad(\sigma\in S_3),\qquad
 \Omega\succeq0,\quad\Omega^\Gamma\succeq0,\\
 \operatorname{Tr}_{r,A^c}\Omega
 =\frac{I_{r,A}}{d^{|A|}}\otimes\operatorname{Tr}_r\Omega
 \qquad(r=1,2,3,\quad |A|\le\lfloor n/2\rfloor).
 \tag{1}
\end{gathered}
$$

The traces discard respectively the indicated sites or all of replica $r$; factors on the right are restored to their original positions. Left **and** right invariance express support on $\operatorname{Sym}^3 H$, not merely commutation. For a true vector all these equations hold by taking the indicated trace of a product, and $\Omega^\Gamma=\rho\otimes\rho\otimes\bar\rho\succeq0$. The linear equations are exactly the lifts of the homogenized flatness equations $\rho_A=(\operatorname{Tr}\rho)I_A/d^{|A|}$ by all polynomials of bidegree $(2,2)$ in $\psi,\bar\psi$: products of two entries of $\rho$ span those multipliers. Rank one, separability across replicas, and arbitrary consequences of the radical of the AME ideal are **not** imposed.

Write $\ell(Q)=\operatorname{Tr}(\Omega Q)$. For every $P\succeq0$, both $\ell(P)\ge0$ and $\ell(P^\Gamma)=\operatorname{Tr}(\Omega^\Gamma P)\ge0$ follow from (1), since the transpose is self-adjoint for the trace pairing. **They use the same $\ell$.** Local unitary products and site permutations $U$ act by $U^{\otimes3}$, and after $\Gamma$ by $U\otimes U\otimes\bar U$. These actions and entrywise conjugation preserve (1) in the unrestricted problem. Thus averaging **the moment**, not the vector, preserves feasibility and permits a real, site-invariant, locally twirled $\Omega$.

Use the ordered letters $(e,r,r^2,s,rs,r^2s)$ with $r=(123)$, $s=(12)$; the local permutation $P(g)$ sends input position $j$ to $g(j)$. On a word $g\in S_3^n$ put $W_g=\bigotimes_iP(g_i)$. Let $L$ be the real part of its expectation averaged over assignments with the same six counts (equivalently, evaluation on the real site average). Constant left and right multiplications of all letters preserve $L$ by replica support. Inversion conjugates the expectation and hence preserves its real part. Left and right multiplication give 36 distinct actions, since $S_3$ has trivial center. Inversion normalizes this group but does not belong to it: a left/right action fixing $e$ is conjugation, whereas inversion is not an automorphism. The 72 actions preserve or exchange the parity triples and exhaust all $2(3!)^2$ such permutations. A coordinate can therefore be named by sorting each triple increasingly, and ordering the triples by total, breaking ties lexicographically.

**Copy deletion (proved; Pandya, Lemma 1).** Relabel so that $z$ sites carry $e$ and $w$ carry $s$. These two letters fix the third leg. Its movers form a set of size $k=n-z-w$. If $k\le\lfloor n/2\rfloor$, that marginal is flat. Removing the third leg at a mover supplies $1/d$ and joins the predecessor in the permutation cycle to its successor. Thus $r,r^2$ leave a swap, and $rs,r^2s$ leave identity; at the other sites $e,s$ retain their two-leg actions. If $h$ counts $r,r^2,s$ after relabelling, the $h$ remaining swaps evaluate to the purity of that set (contract the two copies with those indices exchanged). It follows that

$$
L(g)=d^{-k-\min(h,n-h)}. \tag{2}
$$

This reasoning is for each admissible arrangement before site averaging; it does not assume $\psi$ is site invariant. Below we show that deletion also *suffices* for every flatness equation of the averaged ququart lift.

## 2. Constructing the positive rows (proved)

Put $\omega=e^{2\pi i/3}$ and take the two-dimensional representation $\tau(r)=\operatorname{diag}(\omega,\bar\omega)$, $\tau(s)=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. These matrices satisfy the defining relations of $S_3$. At one site put

$$
 X=\sum_gP(g),\qquad Y=\sum_g\operatorname{sgn}(g)P(g),\qquad
 M=\sum_g\tau(g)\otimes P(g)=
 \begin{pmatrix}A&B\\ C&D\end{pmatrix}.
$$

Each sum is six times an orthogonal projector: for a unitary representation the sum is self-adjoint by inversion and its square is six times itself. In all polynomial formulas below products use **distinct sites**. Site averaging means that words with the same counts have the same expectation, so their coefficients can be collected by multiplying *commuting* letter variables. In this notation $\Delta=AD-BC$ represents the compression of $M\otimes M$ by the auxiliary singlet $(|01\rangle-|10\rangle)/\sqrt2$: its four ordered terms are $(A\otimes D+D\otimes A-B\otimes C-C\otimes B)/2$.

For $a,b,c,m\ge0$, $a+b+2c+m=n$, and an auxiliary vector $v$ on $m$ bits, define the row

$$
R(a,b,c,m;v)=L\!\left(X^aY^b\Delta^c\,v^\dagger M^{\otimes m}v\right)\ge0. \tag{3}
$$

This is a tensor product of PSD factors and compressions thereof. For complex coefficients evaluate on the real average, equivalently take the real coefficient sum paired with $L$ for a diagonal row: the operator and its entrywise conjugate have the same positivity property, as do their site averages.

**Transposed family.** Use (3) with primed forms. Their coefficients **before** transpose, in the letter order fixed above, are

$$
\begin{array}{c|rrrrrr}
 X'&d+1&-1&-1&d+1&-1&-1\\
 Y'&d-1&1&1&1-d&-1&-1\\
 A'&0&1&1&0&1&1\\
 B'&0&-1&1&0&1&-1\\
 C'&0&1&-1&0&1&-1\\
 D'&0&-1&-1&0&1&1
\end{array}.
$$

For the proof put $V_0|a\rangle=\sum_b|abb\rangle$, $W_0=P(s)V_0$, $V_\pm=V_0\pm W_0$. Transposing the third input/output indices fixes $e,s$ and maps the operators of $r,r^2,rs,r^2s$ respectively to $W_0V_0^\dagger,V_0W_0^\dagger,W_0W_0^\dagger,V_0V_0^\dagger$ (for example the $(23)$ swap becomes the unnormalized Bell projector on legs 2 and 3). Substitution gives $(M')^\Gamma=ZZ^\dagger$ with $Z$ the vertical stack of $V_+$ and $-V_-$. Moreover $V_0^\dagger V_0=W_0^\dagger W_0=dI$ and $V_0^\dagger W_0=I$, so $V_\pm^\dagger V_\pm=2(d\pm1)I$ and their ranges have swap parity $\pm$. The transposed scalars are $(d\pm1)(I\pm P(s))-V_\pm V_\pm^\dagger$, i.e. $2(d\pm1)$ times the complementary projections in the respective swap spaces. Thus all the primed products and singlet/vector contractions are PSD **after** $\Gamma$. Trace duality in §1 proves the primed inequality on the original $L$. This argument does not assert that partial transpose preserves products of operators on the same site.

## 3. Calibrating the signs and normalization

**Positive control, AME(15,3) (computer-assisted exact).** Here is the full rational certificate, in contraction rather than expanded-polynomial form. In each line the fields are `family a b c m j multiplier`. Let $u_j$ be the *unnormalized* sum of all length-$m$ bit strings of weight $j$ (including the empty string). In an ordinary row `O`, use $v=u_j+(-1)^{b+c}u_{m-j}$ if $2j<m$, and $v=u_j$ at the allowed middle weight. In a transposed row `T` use $v=u_j$. Multiply (3) by the last integer; no further scale or normalization of $v$ is intended.

<!-- certificate15 -->
```text
O 1 14 0 0 0 46320
O 0 13 1 0 0 1022336
O 1 12 0 2 1 278096
O 0 11 1 2 1 7364448
O 0 12 0 3 0 755664
O 0 10 1 3 0 26970944
O 1 10 0 4 2 688688
O 0 9 1 4 2 10410400
O 1 9 0 5 1 1301300
O 0 8 1 5 1 15327312
O 0 9 0 6 0 25309284
O 0 7 0 8 1 5050188
T 0 3 0 12 1 1009827
T 0 1 1 12 0 8835723
T 0 2 0 13 0 1338687
T 1 0 0 14 0 488430
```

For clarity, the exact expansion algorithm in this and the next calculation is the following. For $\langle u_i|M^{\otimes m}|u_j\rangle$ count string pairs with $t$ common ones. Their contribution is

$$
\sum_{t=\max(0,i+j-m)}^{\min(i,j)}
\binom mj\binom jt\binom{m-j}{i-t}
A^{m-i-j+t}B^{j-t}C^{i-t}D^t. \tag{4}
$$

Extend bilinearly in the basis weights, multiply by $X^aY^b(AD-BC)^c$, substitute the six-letter linear forms, and sum coefficients by the orbits of §1, in $\mathbb Z[\omega]$ (or exactly their real parts). Apply (2) wherever it is available. These finite operations give 448 orbits, 377 fixed and 71 free. In units $F_\eta=3^{15}L(\eta)$ the constant and free parts are

| Family sum | Constant in $3^{15}L$ | Free part |
|---|---:|---|
| Ordinary | $-162437100831360$ | $J$ |
| Transposed | $162421843199616$ | $-J$ |

The check compares **all 71** coefficients: 34 are nonzero in each sum, with opposite signs, and 37 are zero in both. All 16 multipliers are positive. Therefore the sum of nonnegative rows would be $-15257631744/3^{15}=-775168/729$, proving Pandya's fifteen-qutrit contradiction. This check is made both from the printed contractions and independently from the factored Appendix B formulas.

**Negative controls (proved with exact finite-field checks).** For $(n,q)=(4,3),(6,4)$ take the uniform superposition on the linear code with generator $[I\mid B]$, respectively

$$
B=\begin{pmatrix}1&1\\1&2\end{pmatrix},\qquad
B=\begin{pmatrix}1&1&1\\1&2&3\\1&3&2\end{pmatrix}.
$$

In the second matrix the symbols $2,3$ represent $x,x+1$ in $\mathbb F_2[x]/(x^2+x+1)$. Enumeration gives minimum distances 3 and 4. Projection onto either half of any balanced cut is injective by that distance and bijective by size. Thus the flattening is a scaled permutation, giving the required flat marginal.

For $(8,5)$ use amplitudes $5^{-4}\exp(2\pi i\sum_{i<j}A_{ij}x_ix_j/5)$ on $\mathbb F_5^8$. The symmetric zero-diagonal adjacency has successive rows above the diagonal `4004144`, `141330`, `12414`, `2210`, `132`, `22`, `0`. The 35 balanced cross blocks $A_{S,S^c}$ up to transpose have nonzero determinants modulo 5. Internal phases cancel from row orthogonality; the inner product of distinct flattening rows is then a multiple of the sum of a nontrivial additive character and is zero. All rows have squared norm $5^{-4}$. This proves AME in each of the three controls. Their **true** moments satisfy both families simultaneously by §2. As a separate implementation check, exact full auxiliary matrices pass in both families: respectively 22, 50 and 95 matrices **per family**. The $(8,5)$ free values in the order of §5 are $(233,51,-9)/35$ in $5^8L$ units, not the ququart trial.

## 4. Why these are all the blocks of the specified ququart lift (proved)

**Local algebra and weights.** Identify a ququart with two qubits. Write $P_a$ for Hermitian Paulis with binary labels $a\in\mathbb F_2^4$, $P_0=I$, $\operatorname{Tr}(P_aP_b)=4\delta_{ab}$, and commutator sign $(-1)^{[a,b]}$ for the nondegenerate symplectic pairing. Orthogonality gives $\sum_{\operatorname{supp}P\subseteq S}|\operatorname{Tr}(\rho P)|^2=4^{|S|}\operatorname{Tr}\rho_S^2=4^{\max(0,2|S|-8)}$. By subset inversion the total weight of strings of weight $k$ equals

$$
\binom8k\sum_{j=0}^k(-1)^{k-j}\binom kj4^{\max(0,2j-8)}.
$$

This gives $(1,0,0,0,0,840,4620,21000,39075)$. In particular the weight of order six is **not zero**; the missing-weight recurrence of Pandya, Appendix C (Scott endpoints), is inapplicable here. We use marginal flatness itself, not an inference that a weight vector supplies every three-copy constraint.

At one site, simultaneous Pauli conjugation kills $P_a\otimes P_b\otimes P_c$ unless $a+b+c=0$. The surviving patterns are: all zero; one zero at one of three positions; or all nonzero with $[a,b]=0$ or $1$. Within each pattern the Clifford action on labels is transitive. Indeed $(I+iP_v)/\sqrt2$ induces $x\mapsto x+[x,v]v$. Distinct labels pairing to one are joined by the transvection in their sum; distinct nonzero labels pairing to zero can be joined through a label pairing to one with both. To fix the first label $x$ and send $y$ to $y'$ with $[x,y]=[x,y']$, again use $y+y'$ if $[y,y']=1$. For unequal $y,y'$ with $[y,y']=0$, choose $z$ with $[x,z]=[x,y]$ and $[y,z]=[y',z]=1$; then the two transvections through $z$ fix $x$. These linear equations are consistent by nondegeneracy: the only possible dependence is $x=y+y'$, for which both sides of that dependence sum to zero. Signs in the Clifford action can only decrease the number of invariant coefficients. There are thus **at most six**. The six local replica permutations commute even with all $U^{\otimes3}$ and are independent on $|012\rangle$, so they are a basis. For two remaining replicas the same argument gives the identity and the swap. Independent local twirls factor across sites; partial transpose transports the local invariant space bijectively to the mixed one.

Thus there is no missing locally averaged cubic Pauli coordinate in (1). For example $F_{12}=4^{-1}\sum_a P_a\otimes P_a\otimes I$; multiplying by $F_{23}$ retains the full ordered products $P_aP_b$ and their phases. A trace of products of reductions pairs bra and ket ports at each site by precisely such a permutation. This identifies the invariants without replacing signed triple expectations by independent absolute values.

**Exactly 54 independent affine equations in 57 coordinates.** The trace pairing on the tensor product of these commutants is nondegenerate: a nonzero operator $C$ pairs nontrivially with $C^\dagger$. Hence any moment table on the permutation-word basis defines a unique trace-dual operator there. Real inversion-invariance makes it real Hermitian; constant left/right and site identities imply the corresponding operator identities by the same nondegeneracy. Write the two sorted count triples as $(x,y,z;u,v,w)$, with totals $E,O$. The number of nondecreasing triples of total $j$ is $p_j=\sum_{i=0}^{\lfloor j/3\rfloor}(\lfloor(j-i)/2\rfloor-i+1)$ by fixing the least entry. For totals $0$ through $8$ these counts are $1,1,2,3,4,5,7,8,10$. Thus $\sum_{j=0}^3p_jp_{8-j}+\binom{p_4+1}{2}=57$.

To see why (2) misses no equation of (1), trace out the indicated sites of the twirled third replica. Both sides of the resulting equation are invariant on the output space, with three legs on $A$ and two off $A$. Test their difference against the basis just proved: arbitrary permutations on $A$ and identities or swaps off $A$. Precisely the words with third-leg movers contained in $A$ result. The normalized third-leg trace deletes each mover with factor $1/4$ and deletes a fixed leg without a factor. The resulting two-leg word with $h$ swaps has value $4^{-\min(h,8-h)}$ even in the lift: for $h\le4$ delete a moving replica using (1) and normalization; for $h>4$ first multiply by the corresponding whole-replica swap to complement the set. All replicas are equivalent by support. Conversely (2), including its application to two-leg words, enforces each of these tested equalities; nondegeneracy on the output space then gives (1).

Label the maxima $z,w$ by $e,s$. Deletion is possible iff $z+w\ge4$. For these coordinates let $F=4^8L$. From (2) with $h=E-z+w$,

$$
 F=4^{\max(2z-E,\,2w-O)}. \tag{5}
$$

Any other admissible choice $a,b$ with $a+b\ge4$ gives the same answer: $A_0=2a-E$ and $B_0=2b-O$ satisfy $A_0+B_0\ge0$. If $a<z$ then $a+z\le E$ gives $A_0\le 2z-E\le-A_0\le B_0$, leaving the maximum unchanged; likewise for $b<w$. At nondeletable coordinates $z+w\le3$ but $8\le3(z+w)$, hence $z+w=3$. The counts fall one short of the sum for two constant triples of those maxima; lowering one entry by one gives precisely the three types in §5. Thus 54 entries, including normalization, are fixed, and the linear lift imposes no further equation on the three others.

In fact no imaginary parameter survives even before the optional real average. For deletion one may send any prescribed even and odd letters to $e,s$ by left/right actions alone: first translate the even letter to $e$, then conjugate the resulting odd transposition to $s$. The deletion value is real. For a nondeletable histogram, two entries in a parity triple coincide. Exchanging them fixes the histogram and is conjugate, in the order-72 group, to letter inversion (which swaps only $r,r^2$). It is therefore outside the normal index-two left/right subgroup. Its presence in the stabilizer makes inversion of that histogram equivalent to a left/right action, so the site-averaged value equals its conjugate.

**Why all matrix directions are tested.** In the ordinary commutant the local trivial, sign and conjugate-standard representations give scalar, scalar and $2\times2$ matrix blocks, tensored with multiplicity identities. All occur because the orbit of $|012\rangle$ carries the regular representation of $S_3$. $X,Y$ select the scalars, and $M_{ij}=3E_{ij}$ on the matrix block, up to multiplicity: the average for $\tau\otimes\bar\tau$ projects onto the normalized vector $(|00\rangle+|11\rangle)/\sqrt2$. In the mixed commutant the two swap complements described in §2 are nonzero ($d^2(d\pm1)/2>d$ for $d=4$). On the remaining two copies of $\mathbb C^d$ use the isometries $V_+/\lambda_+$ and $-V_-/\lambda_-$ with $\lambda_\pm=\sqrt{2(d\pm1)}$. The four entries of $(M')^\Gamma$ are $\lambda_i\lambda_j E_{ij}\otimes I_d$. These six units exhaust the six-dimensional space; the swap acts on the last block as $\operatorname{diag}(1,-1)$.

For $a,b$ scalar sites of the two kinds, set $t=8-a-b$. The residual block of $\Omega$ or $\Omega^\Gamma$ is $K$ on $t$ auxiliary bits, up to a multiplicity identity. Site symmetry identifies all positions of the same kinds and makes $K$ commute with permutations of the $t$ bits. Entrywise evaluation of the corresponding test gives $\alpha D_0^{\otimes t}K^{\mathsf T}D_0^{\otimes t}$, with $\alpha>0$ (scalar and trace multiplicities), $D_0=I$ or $\operatorname{diag}(\lambda_+,\lambda_-)$. This follows from $\operatorname{Tr}(KE_{ij})=K_{ji}$. In the mixed case we evaluate the *pre*-transpose letter forms on the very same table. The rescaling and transpose preserve and reflect PSD.

Call the resulting matrix $B_0$. It suffices to compress it to $c$ disjoint singlets times a symmetric tensor of $m=t-2c$ bits, one ordering per $c$. Indeed the corresponding projections commute with $B_0$ since they are built from permutations. Their ranges over all orderings span: the orthogonal complement to fully symmetric tensors is the sum of the images of $I-\mathrm{swap}_{ij}$, and each such image is a singlet times an unrestricted tensor on $t-2$ bits. Induct. A negative eigenvector must therefore have a nonzero projection with the same eigenvalue; site permutations identify the orderings.

Before transpose the supported space is fixed by the global replica group; after transpose left/right support under the first-two swap still holds. In the ordinary compression each singlet contributes the determinant sign, the $b$ sign sites contribute $(-1)^b$ under reflection, rotation acts on $u_j$ by $\omega^{m-2j}$, and reflection exchanges $u_j,u_{m-j}$. In the mixed compression swap acts on $u_j$ as $(-1)^j$, with the same $(-1)^{b+c}$ from other factors. Consequently use precisely these bases:

* **Ordinary:** $u_j+(-1)^{b+c}u_{m-j}$, $0\le2j\le m$, $3\mid(m-2j)$; omit zero vectors and use $u_j$ once for an allowed middle weight.
* **Transposed:** $u_j$, $0\le j\le m$, $j\equiv b+c\bmod 2$.

Their matrix entries are the bilinear versions of (3). They are real: the primed coefficients are real, and conjugating ordinary coefficients flips both auxiliary bits, giving a common bit-flip sign on the tested vectors which cancels in each entry. This proves necessity **and sufficiency** of the full Appendix A matrices for (1) after averaging. Finite lists of sampled scalar rows alone would not prove sufficiency.

## 5. The common rational ququart primal

**Certificate (computer-assisted exact).** Use (5) for the 54 fixed coordinates. For the other three, in the order

$$
(0,0,0;2,3,3),\qquad(0,1,1;2,2,2),\qquad(1,1,1;1,2,2),
$$

the following line gives the positive denominator followed by the three numerators for **$F=4^8L$**, not $L$:

<!-- trial84 -->
```text
100000000000000000000 370005439445932048384 246882184244594606080 13500154053293064192
```

This is the single point $F^*$ of `scan/c8_4.trial`. For each quadruple $a+b+2c+m=8$, form the matrix on the indicated basis with (4), substitute $F^*$, and discard empty matrices. Using $F$ rather than $L$ just scales all entries by $4^8>0$. Two independent constructions give:

| Family | Nonempty blocks | Sum of orders | Sum of ranks |
|---|---:|---:|---:|
| Ordinary | 51 | 54 | 54 |
| Transposed | 83 | 149 | 82 |

The [exact matrix ledger](L3/verify_claudeopus55_r1_blocks.txt) gives the indices, bases and entries. One checker uses rational Schur complements (requiring a zero-pivot row to vanish on the remainder); the other enumerates bit-string pairs, forms the orbit coefficients over $\mathbb Z[\omega]$, checks symmetry, and computes **all principal minors** exactly. They are nonnegative. This criterion is sufficient: the coefficients of $\det(tI+G)$ are the sums of principal minors of the corresponding orders, with leading coefficient one. It has no positive real root, so a Hermitian $G$ cannot have a negative eigenvalue. No diagonal shift or tolerance is used at the 67 transposed null directions.

There are even four affinely independent feasible choices: add one to any one numerator above, keeping the denominator fixed, or use the printed point unchanged. All four pass exact minor tests with the same rank sums. In fact $F^*$ itself has a feasible neighbourhood in the three free coordinates: for each block the exact check computes its kernel at $F^*$ and verifies that all three coefficient matrices annihilate that kernel. On its orthogonal complement the block is positive definite, an open condition; intersect these neighbourhoods for the finitely many blocks. The supplementary test on the full symmetric spans $u_0,\ldots,u_m$ also passes at $F^*$ (190 Hermitian blocks, total order 590).

**No separator (proved).** Evaluate any putative finite sum of scalar rows with nonnegative multipliers and arbitrary multiples of (1)'s equalities at $F^*$. Every equality vanishes. Every remaining summand is nonnegative, also for PSD matrix multipliers since $\operatorname{Tr}(ZG)=\operatorname{Tr}(Z^{1/2}GZ^{1/2})\ge0$. It cannot equal a strictly negative constant. This settles the proposed LP certificate search without relying on a solver's failure to find a dual; the full matrix-direction version is a semidefinite test, not a finite LP.

The primal is **not** a decomposition into tensor powers of physical states. Adding more directions of the same averaged matrices cannot help. A genuinely stronger constraint could, for example, require an extension to higher-replica moments with consistent overlap/flatness equations, or impose symmetric separability $\Omega=\sum_i p_i\rho_i^{\otimes3}$ with pure $\rho_i$ and $p_i>0$. To see what the latter adds, pair a flatness equation against a traceless local Hermitian observable $B$ on one replica and the same $B$ on another: the result would be $\sum_i p_i(\operatorname{Tr}(\rho_i B))^2=0$. Each term would vanish; varying $B$ would make every component AME. Neither such a decomposition nor its impossibility is implied by PPT. No proposed strengthening is claimed to exclude the state.

## 6. The twisted-sector alternative: two results, neither a C3 decision

Use physical sites $0,\ldots,7$, $\pi=(0\,4\,2\,6)(1\,3\,7\,5)$, $D=\operatorname{diag}(1,1,-1,-1)$, $T=D_0D_1P_\pi$ with gates at the destinations, and $V=\ker(T+iI)$. Conjugation by $P_\pi$ moves $D_s$ to $D_{\pi(s)}$; hence $T^4=D^{\otimes8}$ and $T^8=I$. Its spectral projector at $-i$ is $\Pi=\frac18\sum_{r=0}^7 i^rT^r$. The sector lift adds $\Pi^{\otimes3}\Omega=\Omega=\Omega\Pi^{\otimes3}$ to (1). Since $T$ is real orthogonal, the mixed characters for a true state are $(-i,-i,+i)$ and the transposed support is $\Pi\otimes\Pi\otimes\bar\Pi$. Full site/Clifford averaging or bare complex conjugation need not preserve this sector. Section 5 is not a sector primal.

### 6.1 A necessary set of cut orbits (proved with exact witnesses)

Name each balanced cut by its half containing 0, and a $\pi$-orbit by the least such name. There are 35 cuts and 13 orbits; `0246` is the cycle cut. Let

$$
\begin{aligned}
 E&=\{0123,0124,0126,0127,0135,0147,0235,0236\},\\
 I_0&=E\cup\{0134,0367\},\qquad I_1=E\cup\{0136,0145\}.
\end{aligned}
$$

**Claim.** Collect the orbit names of the balanced cuts whose flatness a system uses; a single cut counts for its orbit because the twist transports its flatness. If that collection contains neither $I_0$ nor $I_1$, there is an actual pure sector state satisfying those flatness assumptions. Its tensor powers are feasible at any replica number, with all valid ordinary/mixed positivity rows and identities on $V$. This allows all reductions of size at most three and also the cycle cut. Count the cuts **underlying** a specialized equality or sewing: one cannot use constants derived from all-cut AME while counting them as sector-only inputs.

Here are the twelve witnesses in a directly decodable format. A ququart is two bits; pack the bit pairs in site order $(0,4,2,6,1,3,7,5)$, least significant pair first. For a symmetric binary adjacency $A$ on 16 bits with zero diagonal, store its upper triangle in a hexadecimal integer with bit $t$ corresponding to the $t$-th pair $i<j$ in lexicographic order, zero-based. With arithmetic modulo two put $f(x)=\sum_{i<j}A_{ij}x_ix_j+v\cdot x$. The vector has entries $(-1)^{f(x)}/256$ before a site-local basis change. Each line gives `failing-orbits adjacency v gA gB hA hB s`:

<!-- sector12 -->
```text
0123 2b646f2689e0d54e218ba414313d00 5656 1 2 1 0 2
0124 1b3ce3ed5103aa089754064ae2a072 3095 1 1 1 0 0
0126 589d92e65912cac895946652a2a372 1792 1 1 2 1 0
0127 0210408a63b5499c1ab2ce13467610 13076 1 1 0 3 0
0135 69f53fa0c5701dab3029d4861d2e84 8729 1 1 0 3 2
0147 180c826ab95756caae9d6755d3ab7a 1802 1 1 2 1 0
0235 30588cc1321622910c544a898ac254 1567 1 1 3 2 0
0236 3b6cef62c9005a48b094265602a172 3644 1 2 1 0 2
0134,0145 0320610d4bc1a85e13732e0a667910 16142 1 2 1 1 2
0145,0367 0320610352f2699614f3ca1a865e10 10521 1 2 1 1 0
0134,0136 0320610c58f389c61733e202e61f10 794 1 2 1 1 2
0136,0367 0320610173e6291e1c738e0b867c10 15665 1 2 1 1 0
```

For clarity write $X^g Z^h|y\rangle=(-1)^{h\cdot y}|y+g\rangle$ on two bits. Use the Hermitian Paulis $P_J=i^{g_J\cdot h_J} X^{g_J} Z^{h_J}$ for $J=A,B$ (binary dot in the exponent), with the extra sign $i^s$ on $P_A$. Place them at destinations 0 and 1, respectively. Their product after $P_\pi$ has eigenvalue $-i$ on the printed graph state: with $y=\pi x$ and $g,h$ the embedded masks, the checker verifies on all $2^{16}$ inputs that

$$
s+(g_A\cdot h_A)+(g_B\cdot h_B)+2\big(h\cdot y+f(x)-f(y+g)\big)\equiv3\pmod4.
$$

Since both local shifts are nonzero, both signed Paulis are traceless Hermitian involutions. Each is unitarily conjugate to $D$ (two eigenvalues of each sign). Repeat one such change of basis around each corresponding four-cycle: the product commutes with $P_\pi$, carries this eigen-equation to the literal $T\psi=-i\psi$, and leaves all marginal spectra unchanged.

For a set of sites $S$ of size at most four, the phase difference between flattening rows, apart from a constant sign, is a binary character on the complement, labelled by the row difference times $A_{S,S^c}$ (using both bits of each site). Thus every pair of distinct rows is orthogonal iff the cross-block rank is $2|S|$. Their norms are fixed by the common entry magnitude. Exact binary elimination gives flatness on *every* set of size at most three and exactly the listed failures up to orbit on size four, in particular none on `0246`.

The singleton failures force any set meeting every failure to contain $E$. The four remaining failures are the four edges between $\{0134,0367\}$ and $\{0136,0145\}$. To meet every edge one must contain one entire side: missing a vertex on each side misses their edge. Hence the only minimal hitting sets are $I_0,I_1$. If neither is contained, choose the witness whose failure set is missed. Its actual $\rho^{\otimes3}$ and $\rho\otimes\rho\otimes\bar\rho$ satisfy support and positivity; the degree lifts hold by direct substitution on precisely the flat sets used. The same reasoning works for any number of copies. It includes valid sector rotation, rank-two antisymmetrization (the third exterior power of a rank-two space is zero), and sewing whenever its required marginal is flat. For example `0246`, `0127`, `0235` alone cannot distinguish the witness failing only `0123`.

This is a *necessary*, not sufficient, condition on a separator. Independent partial witnesses are not one all-cut state. They can be used to patch separate tests only under an extra hypothesis: if each group's rows, including every entry of its tested Grams, lie in $\mathbb C1\oplus W_j$ and $\mathbb C1+\sum_jW_j$ is a direct sum as functions on unit sector vectors, define a functional by the common value on constants and the chosen partial witness on each $W_j$. This evaluates each group at its own witness and preserves its PSD rows. No such direct-sum hypothesis was established for the joint sector lift.

### 6.2 An all-cut, two-active-replica mixed swap test

For a true sector AME vector set $g(S)=\operatorname{Tr}((\rho\otimes\bar\rho)F_S)=\operatorname{Tr}(\rho_S\rho_S^{\mathsf T})$, with $F_S$ swapping the two active replicas on $S$ (the other ordinary replica is idle). The following is the **entire subtest** claimed feasible:

1. $g(S)=4^{-|S|}$ if $|S|\le4$, by flatness;
2. $g([8])=|\langle\psi,\bar\psi\rangle|^2=0$, since the two eigencharacters of the unitary $T$ differ;
3. $g(\pi S)=g(S)$, since the destination twists are real local orthogonals and both densities transform together;
4. $0\le g(S)\le 4^{|S|-8}$ if $|S|\ge4$ by PSD trace pairing, Hilbert–Schmidt Cauchy–Schwarz and complementary purity;
5. $\sum_S(\prod_{s\in S}\varepsilon_s)g(S)\ge0$ for every $\varepsilon\in\{\pm1\}^8$. This is the expectation of $\bigotimes_s(I+\varepsilon_s F_s)$, a positive multiple of a joint spectral projection of the commuting mixed swaps.

**Exact assignment.** Use item 1 up to size four and $(g_5,g_6,g_7,g_8)=(0,1/64,1/32,0)$ by size thereafter. The equality and interval rows follow at once. For $m$ minus signs the last row is $\sum_{k=0}^8 g_k\sum_i(-1)^i\binom mi\binom{8-m}{k-i}$, taking out-of-range binomials as zero. For $m=0,\ldots,8$ it gives

$$
\frac1{128}(843,408,299,160,91,72,27,16,43).
$$

Thus this explicit LP is feasible. **It is not the common ordinary and mixed idle-replica test.** To see the distinction, let $B_s=|\beta\rangle\langle\beta|$ on the active pair at $s$, $\beta=\sum_{a=0}^3|aa\rangle$. Then $B_s=F_s^\Gamma$ and $0\preceq B_s\preceq4I$. For $t\notin S$ the ordinary PSD test $\bigotimes_{s\in S} B_s\otimes(4I-B_t)$ with identities elsewhere would require $4g(S)-g(S\cup\{t\})\ge0$ by the **shared** trace pairing. At $|S|=5$ the assignment gives $-1/64$. That excludes *this point*, not all extensions of the mixed subtest. No common hard-sector primal or separator, even by combining this point with §5, follows. A genuine next test would retain twist labels and cross-cut shared moments on a full hitting set; no such three-copy dictionary was solved here.

## 7. Computations, replay and sources

The following links distinguish exact computational inputs from checks that merely corroborate them. All paths are relative to this document. The [plan](plan.md) and accepted [L1](L1/proof_claudeopus55_r1.md), [L2](L2/proof_gpt63astra_r1.md), [L3](L3/proof_claudeopus55_r1.md), [L4](L4/proof_claudeopus55_r1.md) are the sources of the assembled argument; the [sector review](L4/review_claudeopus55_r1.md) records the ordinary-row qualification in §6.2.

| Claim | Saved computation and output | What it checks |
|---|---|---|
| Literal certificates in this document | [check_proof_tables.py](check_proof_tables.py) · [output](check_proof_tables.out) | Reads the three printed data tables, runs (4) and rational PSD checks using the baseline routines, and verifies the graph characters, cut ranks and hitting sets directly from the printed masks using integers. Optional `--emit-graphs` [output](check_proof_tables_graphs.out) traces the masks to the prior graph records; those records are not needed to check the masks. |
| Fifteen-qutrit certificate and normalization | [Appendix B expansion](L1/c55r1_certificate15.py) · [output including the 34 coefficients](L1/c55r1_certificate15.out); [operator definitions/check](L1/c55r1_operators.py) · [output](L1/c55r1_operators.out); [independent archive-data expansion and ququart check](check_baseline.py) · [output](check_baseline.out) | The first expansion starts from the paper's factored polynomials, not the ZIP's programs or its certificate JSON. The baseline uses the ZIP as **data**, counts bit-string overlaps and checks all free-coordinate cancellations. |
| Actual-state controls | [Finite-field cut checks](check_negative_controls.py) · [output](check_negative_controls.out); [code moments and graph minors](L1/c55r1_controls.py) · [output](L1/c55r1_controls.out); [graph moments](L1/c55r1_controls85.py) · [output](L1/c55r1_controls85.out) | Cut checks plus §2 suffice for soundness. For the extra moment-level controls the code-state sums count solutions of a linear system over the field; the graph sums diagonalize quadratic forms over $\mathbb F_5$, with one-variable sums $\pm\sqrt5$. PSD is checked exactly, including signs in $\mathbb Q(\sqrt5)$. |
| Ququart affine dimension and common PSD | [Four-point checker](L2/check_dimension_gpt63astra_r1.py) · [output](L2/check_dimension_gpt63astra_r1.out); [independent full-block checker](L3/verify_claudeopus55_r1.py) · [output](L3/verify_claudeopus55_r1.out) · [ledger](L3/verify_claudeopus55_r1_blocks.txt) | First-bit recursion and integer minor tests at four points; independent word expansion, rational principal minors and ranks, kernel annihilation, and full symmetric-span minors over $\mathbb Q(\omega)$. The baseline instead uses Schur complements. |
| Sector barrier and mixed subtest | [Flattening and Pauli checker](L4/witness_barrier_claudeopus55_r1.py) · [output](L4/witness_barrier_claudeopus55_r1.out); [mixed rows](L4/two_replica_mixed_claudeopus55_r1.py) · [output](L4/two_replica_mixed_claudeopus55_r1.out); [independent integer checks](L4/review_claudeopus55_r1_checks.py) · [output](L4/review_claudeopus55_r1_checks.out) | Graphs originate in the [earlier record decoder](../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py). Binary character ranks and fourth-root exponents independently verify the flattening tests and sector character. The last checker includes the failing ordinary Bell row. |

Minimal offline replay from this directory, using the specified Python and leaving assertions enabled:

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B -S .\check_proof_tables.py
& $py -B -S .\check_negative_controls.py
& $py -B -S .\L2\check_dimension_gpt63astra_r1.py
& $py -B -S .\L4\review_claudeopus55_r1_checks.py
```

All four commands were replayed for this assembly: [printed tables](check_proof_tables.out), [actual-state controls](assembly_controls.out), [four common points](L2/assembly_dimension.out), and [sector checks](L4/assembly_sector.out). The extended L1/L3 checkers use NumPy for some diagnostics; run them from their respective directories with `-B` and without `-S`. Their floating-point eigenvalues, random tests and norm residuals are **numerical**, not evidence for any exact conclusion above.

**Literature and context.** P. Pandya, *Absolutely maximally entangled states of fifteen qutrits do not exist*, [arXiv:2612.37243v1](https://arxiv.org/abs/2612.37243v1), 22 December 2026: §§2.1–2.3 (two copies), §§3.1–3.3, Lemma 1, Thm. 1, Appendix A, Eq. (5) and Appendix B (three-copy test and certificate), §5 (ququart feasibility), §4 and Appendix C (the distinct endpoint argument). Local [abstract](pandya-2612.37243v1-abs.html), [HTML](pandya-2612.37243v1.html), [PDF](pandya-2612.37243v1.pdf), and [verification ZIP](ame15-3-v2-verification.zip) were compared with the [arXiv deposit](https://arxiv.org/src/2612.37243v1/anc/ame15-3-v2-verification.zip) using the [source check](L2/review_checks_claudeopus55_r1.py) ([fetch log](L2/assembly_sources.out)). In particular `witness15.json` and `scan/c8_4.trial` are inputs, not executable dependencies.

H. C. Jung, *Weight enumerators and symplectic moment tests for AME(8,4) and AME(11,3)*, v1.0.1, [Zenodo 24978729](https://doi.org/10.5281/zenodo.24978729), §2, Prop. 1 and Table 1, and the symplectic tests in §§3, 6 ([local PDF](jung-zenodo-24978729.pdf)): the weights are exact; a numerical result on 188 blocks after a $10^{-6}$ shift is not unshifted exact PSD. See also A. J. Scott, *Phys. Rev. A* **69**, 052330 (2004), [DOI](https://doi.org/10.1103/PhysRevA.69.052330); F. Huber, C. Eltschka, J. Siewert and O. Gühne, *J. Phys. A* **51**, 175301 (2018), [DOI](https://doi.org/10.1088/1751-8121/aaade5).

The earlier [signed Pauli LP](../../aletheia/b6f17083-ae42-422e-b3c8-af4a8d101049/review_1.md) has an exact feasible point for its specified rows. The [sector moment SDP](../../aletheia/7faffc0a-2d73-4ee7-bb43-4cb19a438070/review_1.md) has a softened witness with 24 variances released, not a hard-sector solution. These and the [C3 structural plan](../c3-structural-8e60bbc6/plan.md), [overall status](../../../REPORT.md) and [24 December literature note](../../literature_tricks.md) motivate the tests. None of their numerical or open claims is needed for the non-separation result.

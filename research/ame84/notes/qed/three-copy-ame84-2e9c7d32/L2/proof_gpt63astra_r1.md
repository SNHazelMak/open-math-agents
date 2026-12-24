# L2 — Exact size of the unrestricted three-copy relaxation

**Proved.** For eight ququarts, after averaging, the specified normalized relaxation is equivalent to the two full matrix families of Pandya, Appendix A, evaluated on **one** table of 57 real permutation moments. The linear equations fix precisely 54; the other three are listed below. This is an equivalence of feasibility tests, not an equivalence to existence of a pure state.

**Computer-assisted exact strengthening.** Even with both positivity conditions imposed, the affine dimension is three: four affinely independent rational tables pass all the matrix tests. No numerical result is needed.

## 1. Which lift is being reduced? (Proved)

Write $d=4$, $H=(\mathbb C^d)^{\otimes 8}$, and group the three replicas site by site when convenient. The moment operator $\Omega$ on $H^{\otimes3}$ is Hermitian, has trace one, and satisfies

$$
U_\pi\Omega=\Omega=\Omega U_\pi\qquad(\pi\in S_3),
\qquad \Omega\succeq0,\qquad \Omega^\Gamma\succeq0.
$$

Here $U_\pi$ permutes the three **whole** replicas and $\Gamma$ is transpose on the entire third one in the product basis. The first requirement is support on the symmetric cube, not just commutation. Let $\operatorname{Tr}_{r,B}$ discard the sites $B$ of replica $r$, and $\operatorname{Tr}_r$ discard it completely. The remaining equations, with factors put in their indicated positions, are

$$
\operatorname{Tr}_{r,A^c}\Omega
=\frac{I_{r,A}}{d^{|A|}}\otimes\operatorname{Tr}_r\Omega,
\qquad |A|\le4,\quad r=1,2,3. \tag{1}
$$

Indeed homogenize flatness as $\rho_A=(\operatorname{Tr}\rho)I_A/d^{|A|}$ with $\rho=|\psi\rangle\langle\psi|$. Pair each matrix entry of this equation with arbitrary products of two entries of $\rho$. These products span the bidegree-$(2,2)$ polynomials, and the resulting linearized equalities on $\rho^{\otimes3}$ are exactly (1). Conversely every entry of (1) is such a lift. Left and right symmetry enforce the monomial identifications separately on ket and bra indices. Normalization and tracing out legs recover the lower-degree moments. For a true normalized AME state, $\Omega=\rho^{\otimes3}$ satisfies these conditions, including $\Omega^\Gamma=\rho\otimes\rho\otimes\bar\rho\succeq0$. No other ideal, rank, or separability condition is assumed.

Conjugating by $U^{\otimes3}$ for an independent local Clifford product or site permutation $U$ preserves these constraints: in the transposed cone the conjugating operator is $U\otimes U\otimes\bar U$, and site permutations just permute (1). Entrywise conjugation also preserves them. Convex averaging therefore loses no feasibility. Below we use the real average; in fact the surviving moments are real even without that last averaging, as shown in §3. None of this imposes symmetry on a hypothetical pure vector, or assumes that these maps preserve a twisted sector.

## 2. Local algebra and Pauli moments (Proved)

Use Hermitian two-qubit Paulis $P_a$ indexed by $a\in\mathbb F_2^4$, with $P_0=I$, $\operatorname{Tr}(P_aP_b)=4\delta_{ab}$ and commutator sign $(-1)^{[a,b]}$ for the nondegenerate binary symplectic form. A Pauli acting on all three local replicas multiplies $P_a\otimes P_b\otimes P_c$ under conjugation by the character of $a+b+c$. Thus a Clifford invariant has support only at $c=a+b$. There are at most six invariant coefficients:

* all labels zero;
* exactly one zero, in one of three positions;
* all nonzero, with $[a,b]=0$ or $1$.

Here is the transitivity argument, including stabilizers. Conjugation by $(I+iP_v)/\sqrt2$ lifts the transvection $x\mapsto x+[x,v]v$, by multiplying out the commuting and anticommuting cases. Nonzero distinct $x,y$ with $[x,y]=1$ are joined by the transvection in $x+y$; otherwise pass through a label pairing to one with both, which exists by nondegeneracy and independence. Fix the first nonzero label $x$. Two choices $y,y'\notin\{0,x\}$ with the same pairing with $x$ are joined while fixing $x$ by the transvection in $y+y'$ if $[y,y']=1$. For distinct $y,y'$ with $[y,y']=0$, choose $z$ with

$$
[x,z]=[x,y],\qquad [y,z]=[y',z]=1.
$$

The only possible dependence of the three left-hand forms comes from $x=y+y'$, in which case $[x,y]=0$ and the system is consistent. The two transvections through $z$ fix $x$. This proves transitivity within each pattern; signs of the Clifford lift can only *decrease* the dimension from one per pattern.

Conversely the six replica permutation matrices $P(g)$, $g\in S_3$, commute with every $U^{\otimes3}$ and are independent by their action on $|012\rangle$. They are therefore a basis of both the Clifford and unitary commutants. The same Pauli argument on two replicas gives just $I$ and the swap. For independent sites the commutant is the tensor product of the local ones, since the averaging projections factor. Partial transpose carries the three-leg invariant space bijectively to the mixed one, by intertwining the two conjugation actions. It need not preserve multiplication.

In particular no averaged cubic Pauli contraction introduces another variable. For example the local swap is $d^{-1}\sum_a P_a\otimes P_a$, by trace orthogonality; multiplying the $12$ and $23$ swaps gives $d^{-2}\sum_{a,b}P_a\otimes P_aP_b\otimes P_b$, retaining even the imaginary phases. Reversing the order gives the other cycle. More generally the twirl of **any** test operator lies in the above span. Contracting three reduced densities by ordinary matrix traces also gives permutation tests: at each site their bra and ket indices are paired by the local wiring permutation, including fixed points for traced legs.

For reference, the weight sum for strings supported inside a given $j$-set is $d^j\operatorname{Tr}(\rho_S^2)=4^{\max(0,2j-8)}$ by orthogonality and complementary Schmidt spectra (or the swap argument below in the lift). Thus the exact-support weight summed over all $k$-sets is

$$
\binom8k\sum_{j=0}^k(-1)^{k-j}\binom kj4^{\max(0,2j-8)},
$$

giving $(1,0,0,0,0,840,4620,21000,39075)$ by binomial inversion. This agrees with Jung, Proposition 1 and Table 1; no shifted SDP bound is used.

## 3. Coordinates and all the flatness equations (Proved)

For a word $g=(g_i)_{i=1}^8$ let $W_g=\bigotimes_i P(g_i)$ and $L(g)=\operatorname{Tr}(\Omega W_g)$. The trace pairing on the tensor-product commutant is nondegenerate: for a nonzero element $B$ its adjoint belongs to the same space and $\operatorname{Tr}(BB^\dagger)>0$. Since the words are a basis, **every** table defines a unique trace-dual operator in this space. A real inversion-invariant table gives a real Hermitian operator by uniqueness. Site symmetry and constant left and right multiplication of all letters correspond exactly to site invariance and replica support: for example $\operatorname{Tr}((\Omega U_\pi-\Omega)W_g)=0$ for every $g$ forces $\Omega U_\pi=\Omega$ by the same pairing. Thus passing to tables does not omit operator constraints.

Use letters $e,r,r^2,s,rs,r^2s$ with $r=(123)$, $s=(12)$, acting by sending each input to its destination. Site averaging keeps only multiplicities. Inversion conjugates the expectation, hence fixes the real table. Constant left/right multiplication gives 36 distinct letter permutations (the kernel is the diagonal center). Inversion normalizes this group and is outside it: it fixes $e$ but is not an automorphism of the nonabelian group. All 72 operations preserve or exchange the two parity triples, so they exhaust their wreath product of order $2(3!)^2$. Consequently sort each triple increasingly and order the two triples by total, breaking ties lexicographically. Denote the result by $(x,y,z;u,v,w)$, with $z,w$ maxima, not necessarily the original counts of $e,s$.

For a total $j$ the number of sorted triples is

$$
p_j=\sum_{a=0}^{\lfloor j/3\rfloor}\big(\lfloor(j-a)/2\rfloor-a+1\big)
$$

by fixing the smallest entry $a$. For $j=0,\ldots,8$ this gives $1,1,2,3,4,5,7,8,10$. Hence the number of coordinates is

$$
\sum_{j=0}^3p_jp_{8-j}+\binom{p_4+1}2
=10+8+14+15+10=57.
$$

**Completeness of copy deletion.** By support it suffices to use (1) for the third replica. Each difference in (1) belongs to the output commutant: three legs on $A$ and two elsewhere, by equivariance of partial trace. Testing its trace against all three-leg permutations on $A$ and all two-leg permutations outside is necessary and sufficient by §2 and nondegeneracy. On the left this tests precisely words whose movers of replica three are contained in $A$. On the right a normalized trace on the third leg leaves $e,s$ unchanged on the remaining legs and sends $r,r^2$ to $s/d$, $rs,r^2s$ to $e/d$. Indeed deleting a point from its cycle joins its predecessor to its successor, with a free summed index only for a fixed point. These rules also cover extra fixed sites in $A$.

In particular the two-replica word of $h$ swaps has value $d^{-\min(h,8-h)}$: for $h\le4$ delete one of its moving replicas using (1), leaving the identity, and for $h>4$ multiply by the global swap to complement the set. Now label a largest even count $z$ by $e$ and a largest odd count $w$ by $s$. With $E=x+y+z$, $O=u+v+w$, $k=8-z-w$ and $h=E-z+w$, deletion is possible iff $k\le4$ for some relabeling, equivalently $z+w\ge4$. It fixes

$$
L=d^{-k-\min(h,8-h)},\qquad
F:=4^8 L=4^{\max(2z-E,\,2w-O)}. \tag{2}
$$

The second form also proves consistency of every admissible deletion. For any chosen even and odd counts $a,b$ with $a+b\ge4$, put $A'=2a-E$, $B'=2b-O$. Then $A'+B'\ge0$. If replacing $a$ by a larger count $z$ in the same triple, $a+z\le E$ gives $2z-E\le-A'\le B'$, so the maximum is unchanged. Repeat for the odd triple, and note that exchange merely swaps the two arguments. This proves both necessity and sufficiency of (2) for all (1), given normalization and replica symmetry. In particular no other lift of a flat marginal times a bidegree-$(2,2)$ polynomial can couple the remaining table entries.

For an undetermined entry $z+w\le3$ while $8\le3(z+w)$. Thus $z+w=3$ and the six counts fall just **one** short of their two respective constant triples of maxima. Exactly one entry is lower by one. Up to exchange this gives precisely

$$
(0,0,0;2,3,3),\qquad (0,1,1;2,2,2),\qquad (1,1,1;1,2,2).
$$

So 54 entries are fixed. In fact, without taking the real average first, any prescribed even/odd pair can be sent to $e,s$ by left/right multiplication alone: translate the even letter to $e$ and conjugate the resulting transposition to $s$. Thus all deletable words have real moments. For the other words, a transposition of equal counts stabilizes the histogram and is outside the order-36 subgroup (it is conjugate in the order-72 group to inversion, which swaps just $r,r^2$). Its presence in the stabilizer makes the two group orbits identical, so inversion fixes these moments too.

## 4. Equivalence to the full Appendix A matrices (Proved)

L1 gives positivity of the individual tests. We need also the converse for the averaged operator. We detail this because nonnegativity on a finite list of scalar directions alone would not suffice.

**Local matrix units.** In either family the local commutant is a direct sum of two scalar blocks and one $2\times2$ block, each tensored with the identity on its physical multiplicity. In the ordinary case this follows by decomposing the physical $S_3$ action into trivial, sign, and the standard representation in the conjugate basis $\bar\tau$, where

$$
\tau(r)=\mathrm{diag}(\omega,\bar\omega),\qquad
\tau(s)=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\qquad \omega=e^{2\pi i/3}.
$$

These are all the irreducibles (the standard one has no invariant line and the squared dimensions sum to six); the orbit of $|012\rangle$ contains the regular representation. The operators $X,Y$ are six times the first and second projectors. On the standard summand $M=\sum_g\tau(g)\otimes P(g)$ has entries $M_{ij}=3E_{ij}\otimes I$ by matrix coefficient orthogonality, zero elsewhere. Equivalently, the invariant line of $\tau\otimes\bar\tau$ is spanned by $(|00\rangle+|11\rangle)/\sqrt2$.

For the transposed case use the Appendix A primed forms **after** applying the local transpose to the physical third leg. With $V|a\rangle=\sum_b|abb\rangle$, $W=P(s)V$, set $V_\pm=V\pm W$, $\lambda_\pm=\sqrt{2(d\pm1)}$. By L1 the two scalar forms are $\lambda_\pm^2$ times the projections onto the respective swap eigenspaces orthogonal to $\operatorname{im}V_\pm$ (both nonzero since $d^2(d\pm1)/2>d$). Identify the two copies of $\mathbb C^d$ in the remaining space by the orthogonal isometries $V_+/\lambda_+$ and $-V_-/\lambda_-$. Then the entries of the transposed $M'$ are $\lambda_i\lambda_j E_{ij}\otimes I_d$ on that space and zero elsewhere. Together the six units exhaust the mixed commutant by dimension. The physical swap $s$ acts there as $\mathrm{diag}(1,-1)$.

**Global blocks.** In the appropriate commutant decompose $\Omega$ or $\Omega^\Gamma$ by the sites carrying the first scalar, second scalar, or matrix summand. For fixed respective counts $a,b,t$, all assignments are equivalent by site permutations. The nontrivial matrix is a Hermitian operator $K$ on $(\mathbb C^2)^{\otimes t}$, tensored with a multiplicity identity, and commutes with permutations of these $t$ factors. The matrix $B$ obtained by evaluating $X^{\otimes a}Y^{\otimes b}M^{\otimes t}$ entrywise in the moment functional is

$$
B=\alpha D^{\otimes t}K^{\mathsf T}D^{\otimes t},\qquad \alpha>0,
$$

where $D=I$ in the ordinary case and $D=\mathrm{diag}(\lambda_+,\lambda_-)$ in the mixed case. This follows directly from $\operatorname{Tr}(KE_{ij})=K_{ji}$, absorbing scalar factors and multiplicity dimensions into $\alpha$. In the mixed case the primed forms **before** transpose are evaluated on exactly the original table, since $\Gamma$ is self-adjoint for the trace pairing. Transposition and invertible positive diagonal congruence preserve and reflect PSD. Thus it suffices and is necessary to test $B\succeq0$.

**Why the singlet compressions suffice.** For $0\le2c\le t$ set $m=t-2c$, $\epsilon=(|01\rangle-|10\rangle)/\sqrt2$. Project onto

$$
\epsilon^{\otimes c}\otimes\operatorname{Sym}^m(\mathbb C^2)
$$

in any disjoint pairing and ordering. All these projections commute with $B$, being products of pair antisymmetrizers and symmetrization of the remaining slots. Their ranges span: the orthogonal complement of the fully symmetric tensors is the sum of the images of $I-\mathrm{swap}_{ij}$, since the common kernel is the symmetric space. Each image is one singlet tensored with the remaining unrestricted space. Induct on the number of slots. If $B$ had a negative eigenvector, some such projection would give a nonzero eigenvector with the same eigenvalue. By permutation invariance only one ordering per $c$ needs testing. Each singlet contraction gives $AD-BC$ in the commutative site-averaged notation for $M=\left(\begin{smallmatrix}A&B\\ C&D\end{smallmatrix}\right)$, expanding the four products and identifying exchanged sites.

**Support within a compression.** In the ordinary case the left/right replica equations restrict $B$ to the fixed subspace for $\mathrm{sgn}^b\,\tau^{\otimes t}$ (transpose replaces the physical representation by its conjugate). In the mixed case $s$ still fixes both sides after $\Gamma$, so the corresponding operator is $(-1)^b\mathrm{diag}(1,-1)^{\otimes t}$, commuting with the diagonal scaling. Each singlet contributes the determinant character. Write $u_j$ for the sum of bit strings of weight $j$ in $m$ slots. Rotation acts by $\omega^{m-2j}$ and reflection exchanges weights $j,m-j$ in the ordinary case; in the mixed case the swap acts by $(-1)^j$ on the remaining slots. Hence the only required bases are precisely

* ordinary: $u_j+(-1)^{b+c}u_{m-j}$ for $0\le 2j\le m$, $3\mid m-2j$, omitting zero and using $u_j$ once at an allowed middle weight;
* transposed: $u_j$ for $0\le j\le m$, $j\equiv b+c\pmod2$.

The compressed matrices are real: the mixed forms have real coefficients, and conjugation of ordinary $M$ on coefficients flips both auxiliary bits. The contracted vectors including singlets have the same bit-flip eigenvalue $(-1)^b$, so it cancels in each entry. Thus real direction tests suffice even for complex PSD. We have proved equivalence to all the matrices in Pandya, Appendix A, Eq. (5) and “Matrix tests used in the comparisons,” not just necessity.

## 5. Are all three directions still free? (Computer-assisted exact)

The independent [checker](check_dimension_gpt63astra_r1.py) and [output](check_dimension_gpt63astra_r1.out) certify more than the linear count. In the displayed free order, let

$$
N=(370005439445932048384,\ 246882184244594606080,\ 13500154053293064192),
\qquad q=10^{20}.
$$

The four choices for the free $F$ entries are $N/q$ and $(N+e_i)/q$, $i=1,2,3$, with $e_i$ coordinate unit vectors. The first is Pandya's ancillary `scan/c8_4.trial`; the other three are perturbations. The checker reads only these integers from the ZIP, not its code. It enumerates the sorted words, uses (2), and expands each matrix entry by the first-bit recursion for $\langle u_i|M^{\otimes m}|u_j\rangle$ (choose the first row and column bit and decrement the weights accordingly). It multiplies by the indicated determinants and scalars, retaining the phase exponent modulo three. For each evaluated entry the two nonconstant phase coefficients agree, so $\omega+\omega^2=-1$ gives the exact real integer after multiplying by $q4^8$. It checks symmetry and **all** principal minors by integer cofactor expansion, which is equivalent to PSD for real symmetric matrices. The 51 ordinary matrices have total order 54 and rank sum 54; the 83 transposed matrices have total order 149 and rank sum 82 at each point. The differences span all three directions, so there is no additional affine equality from positivity. This does not assert that any of these tables is realizable.

Replay from this directory with assertions enabled:

```powershell
& 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe' -B -S .\check_dimension_gpt63astra_r1.py
```

**Sources.** P. Pandya, *Absolutely maximally entangled states of fifteen qutrits do not exist*, [arXiv:2612.37243v1](https://arxiv.org/abs/2612.37243v1), 22 December 2026, §§2.1–2.2, 3.1 (Lemma 1 and footnote 1), 3.2, 5 and Appendix A, pp. 6–7; [ancillary verification archive](https://arxiv.org/src/2612.37243v1/anc/ame15-3-v2-verification.zip). H. C. Jung, *Weight enumerators and symplectic moment tests for AME(8,4) and AME(11,3)*, [Zenodo 24978729](https://doi.org/10.5281/zenodo.24978729), §2, Proposition 1 and Table 1. The sufficiency and dimension arguments above concern only the relaxation stated in §1.

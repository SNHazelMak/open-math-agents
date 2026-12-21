# C1 — Exact quadratic lift of the full mixed Pauli system

**Status: C1 proved, with computer-assisted exact row and gauge counts. L3 is not settled by this equivalence.** The auxiliary matrix is determined uniquely by the real Hermitian coordinates; no separate unitarity equation, inverse variable, or rank condition is missing.

Use the [L1–L2 conventions](../../twisted-44-nogo-96644ba6/plan.md) and the [reviewed Cayley reduction](../../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/draft_1.md), §§1–4 ([independent review](../../../aletheia/d92ee5fb-323e-4e01-afa9-c546b27d9322/review_1.md), items 1–4). Set $n=256$. The unscaled coefficient matrix has rows in $A=(0,4,2,6)$ and columns in $B=(1,3,7,5)$. A cycle-flat unit vector has coefficient matrix $U/16$, with $U$ unitary. The literal sector condition is $RUR^{-1}=-iU$ because $R$ is real orthogonal. Its mixed Pauli expectations are $\operatorname{tr}(U^\dagger P U Q^{\mathsf T})/256$.

### 1. Which traces to test

**Proved.** In the original basis, pack both halves in the order $A,B$, two bits per ququart, least significant site first. Write $w(x,z)=i^{|x\cap z|}X^xZ^z$ and $g=\mathtt{0xAAAA}$ (all high bits). Since $T^4=Z^g$ and $(-i)^4=1$, the state is fixed by $Z^g$. A label anticommuting with $Z^g$ has zero expectation. For a commuting label, right multiplication by $Z^g$ preserves its expectation and replaces $z$ by $z\oplus g$ in the Hermitian representative, with sign $(-1)^{|x\cap z\cap g|-|x\cap g|/2}$. This sign is the ratio of the two defining powers of $i$. Conjugation by $T$ also preserves expectations: it rotates the labels and multiplies by $-1$ per high $X$ bit landing on either twisted site. The fourth rotation acts trivially on these commuting labels, and rotation commutes with right multiplication by $Z^g$.

Start with all mixed, nonidentity-on-both-halves strings supported on each of the twelve oriented L2 representatives, including proper supports. In each signed orbit consider the four rotations with and without multiplication by $Z^g$. If opposite signs occur at the same label, its expectation equals its negative. If a nonidentity one-sided label occurs, its expectation is zero because both cycle marginals are $I/n$. No starting label can reach identity: the identity orbit contains only $I$ and $Z^g$, neither a mixed four-site test. From each remaining orbit retain its least packed label $(z\ll16)+x$, once. Call their union $W$. Every discarded test is automatic or agrees up to sign with a retained test, and every retained test arises from a starting test, even when its chosen representative has weight above four. Thus the vanishing conditions are equivalent on the entire block-unitary slice. Complementarity in L2 is used for **flatness of a cut**, never to equate individual traces.

**Computer-assisted exact.** The [foreground replay](verify_gpt62astra_r1.py) compares the actual sets of packed labels, not just their sizes, between `pauli_rows.py:cut_rows` and the independent `review_1_checks.py:rows_for` on all twelve original representatives. Its [output](verify_gpt62astra_r1.out) gives 765,900 occurrences before reduction, 382,956 commuting occurrences, 382,732 surviving occurrences, and $|W|=299{,}140$ after taking the union. No independence of these rows is asserted.

### 2. A feasible orbit has a representative in the reviewed gauge

**Proved.** Change basis on each high bit by a Hadamard, transforming the state and observables together. Now $R$ rotates the four positions and flips the high bit at destination 0. Its fourth power flips every high bit, so none of its word orbits has length dividing four, and $R^8=I$. Label the 32 orbits by their least words in increasing order and their positions by $t\in\mathbb Z/8$ starting there.

To specify the reference, separate each half-word into its even-position pair $u$ and odd-position pair $v$, so $R(u,v)=(sv,u)$, where $s$ swaps the two digits and flips the new first high bit. Its four-word cycles are based at their least pairs (least significant digit first). Define $e(s^tu_{\min})=t\bmod4$, and let $f$ exchange the cycles based at 0 and 1 position by position, fixing the other pairs. The reviewed reference is

$$
U_0|u,v\rangle=i^{e(u)+e(v)}|f(u),f(v)\rangle.
$$

This is unitary and $U_0R=iRU_0$, since $fs=sf$ and $e(sv)=e(v)+1\bmod4$. Thus every slice unitary is exactly $U_0V$ for a unitary $V$ commuting with $R$, and conversely. Also $U_0$ factors as a tensor product of its even- and odd-pair maps. Its normalized coefficient vector $\psi_0$ is therefore a unit product across the physical cut $0127$ (even positions in both halves) and its complement.

On the left and right of a feasible $U$ allow independent repeated gates $K^{\otimes4}$ where $[K,X_{\rm high}]=0$ and $K$ is unitary. These gates commute with $R$ and preserve each cut's flatness: left multiplication acts on $A$, right multiplication by a gate acts by its transpose on $B$, and both are on-site. In particular they preserve feasibility of *all* the L2 equations, though not each trace value away from feasibility. On this compact orbit choose a maximizer of $|\det(I+U_0^\dagger U)|$. A scalar phase is available among the repeated gates, and $\det(I+zV)$ is a polynomial with constant term one, so the maximum is positive. Write $V=U_0^\dagger U$ at this representative. Then

$$
H=-i(V-I)(V+I)^{-1}
$$

is centralizing and Hermitian: on an eigenvalue $e^{i\theta}$ it has real eigenvalue $\tan(\theta/2)$. In particular this gauge selection remains valid even when the *initial* representative is at the Cayley pole.

For a Hermitian infinitesimal right generator $L$, differentiating the log modulus along $Ve^{itL}$ gives at zero

$$
0=\operatorname{Re}\operatorname{tr}\big((I+V)^{-1}V iL\big)
=-\tfrac12\operatorname{tr}(HL),
$$

since $(I+V)^{-1}V=(I+iH)/2$. For left multiplication of $U$, cyclicity gives the same formula with $U_0^\dagger L U_0$. The one-site Hermitian commutant of $X_{\rm high}$ is spanned by the eight Paulis having high factor $I$ or $X$. Repetition differentiates to a sum over the four positions. Thus the trace equations on $H$ have fifteen rows: $I$, the seven collective nonidentity generators, and their seven left conjugates (the scalar row is shared).

**Computer-assisted exact.** In orbit coordinates $H_{(a,t),(b,t+d)}=h_{abd}$, where $h_{ba,-d}=\overline{h_{abd}}$. Keep the lexicographically smaller triple of each conjugate pair with real then imaginary coordinate, and one real coordinate for each of the 64 self-paired triples. This gives $32^2\cdot8=8192$ real coordinates. The replay above regenerates the fifteen trace rows divided by eight (eight simultaneous translates per entry). In the reviewed ordering their zero-based columns

```
0, 1, 8, 9, 22, 23, 24, 38, 39, 42, 43, 130, 504, 512, 992
```

have determinant $65{,}536$, also verified by the independent `gauge` in `review_1_checks.py`. Solving for these pivot coordinates is homogeneous rational linear substitution. It produces exactly the stated $8{,}177$ free coordinates, without assuming the local group acts freely.

### 3. Both radii are lossless for the decision problem

**Upper bound (proved; for the chosen representative).** At the determinant maximum consider the allowed global phase and set

$$
p(t)=e^{-int/2}\det(I+e^{it}V)/\det(I+V)
     =\prod_{j=1}^n\big(\cos(t/2)-h_j\sin(t/2)\big)
$$

for the real eigenvalues $h_j$ of $H$. This is real, $p(0)=1$, and $|p(t)|\le1$. In particular $p'(0)=0$. Taking two log derivatives near zero (where $p>0$) gives $-p''(0)=(n+\sum_jh_j^2)/4$. As $n$ is even, $p$ has integral frequencies of degree at most $d=n/2$. Its even part equals $P(\cos t)$ for a polynomial of degree at most $d$, with $|P|\le1$ on $[-1,1]$ and $P'(1)=-p''(0)$. At the nodes $x_k=\cos(k\pi/d)$ the Lagrange basis has $\operatorname{sign}\ell'_k(1)=(-1)^k$: for $k>0$ differentiate the factor $x-1$ and count the $k$ negative denominator factors; for $k=0$ the derivative is $\sum_{j>0}(1-x_j)^{-1}>0$. Hence

$$
P'(1)\le\sum_k|\ell'_k(1)|=T_d'(1)=d^2,
$$

by interpolating $T_d(\cos t)=\cos(dt)$. This gives $\operatorname{tr}H^2\le n(n-1)=65280$. The upper bound need not hold at every finite chart point.

**Lower bound (proved; for every finite chart point flat on $0127$).** Write $r=\operatorname{tr}H^2/n$. The reference overlap is $\langle\psi_0,\psi\rangle=\operatorname{tr}V/n$. Its modulus is at most $1/16$ when $0127$ is flat: projection of the state onto the unit reference product's first factor has squared norm $1/256$. On the other hand

$$
\operatorname{Re}\operatorname{tr}V/n
=1-\frac2n\sum_j\frac{h_j^2}{1+h_j^2}
\ \ge\ 1-\frac{2r}{1+r}=\frac{1-r}{1+r},
$$

by concavity of $s/(1+s)$ for $s\ge0$. Comparing real part directly to modulus gives $(1-r)/(1+r)\le1/16$, hence $\operatorname{tr}H^2\ge256(15/17)=3840/17$. No squaring or sign assumption on the lower estimate is necessary.

### 4. Quadratic lift and converse

**Proved.** Use unrestricted complex coefficients $v_{abd}$ for the centralizer of $R$: $V_{(a,t),(b,t+d)}=v_{abd}$ for $0\le a,b<32$ and $d\bmod8$. This describes the centralizer exactly because commuting with the permutation is invariance under simultaneous shift of both indices. Unlike $h$, $v$ is not subject to any Hermitian pairing. There are $2\cdot32^2\cdot8=16{,}384$ auxiliary real coordinates. In them $V(I-iH)=I+iH$ means one complex equation per triple:

$$
v_{abd}-i\sum_{c=0}^{31}\sum_{e=0}^{7}v_{ace}h_{cb,d-e}
=\delta_{ab}\delta_{d0}+i h_{abd},
\qquad d-e\bmod8 .
$$

Indeed the intermediate index in the matrix product is $(c,t+e)$. Real and imaginary parts give 16,384 real equations of degree at most two after pivot substitution.

For each retained *physical* $w$, use factors $P_w,Q_w$ in the **changed** basis: conjugating its high bit by Hadamard interchanges $X,Z$ and negates $Y$. Evaluate

$$
q_w(V)=\operatorname{tr}\big((U_0V)^\dagger P_w(U_0V)Q_w^{\mathsf T}\big).
$$

This is a homogeneous quadratic in the real and imaginary parts of $v$: the matrices of the fixed data have Gaussian integer entries. It is real by cyclicity and Hermiticity of both factors $(U_0V)^\dagger P_w(U_0V)$ and $Q_w^{\mathsf T}$, hence has rational real coefficients. The transpose is the one from coefficient-vectorization; the physical label list alone is not a list already in the changed basis.

*Forward:* given any full L2 solution, choose the local representative in §2. It is still feasible, so all $q_w$ vanish by §1. Its $H$ belongs to the reviewed gauge, the Cayley relation holds, and §3 gives both shell inequalities.

*Reverse:* for any real point in the proposed lifted system, $I-iH$ is invertible because $|1-ih_j|^2=1+h_j^2>0$. Thus $V=(I+iH)(I-iH)^{-1}$ is the **unique** auxiliary matrix at this $H$. Its eigenvalues $(1+ih_j)/(1-ih_j)$ have unit modulus, and it commutes with $R$. Hence $U=U_0V$ is a genuine unitary in the required character, and §1 now upgrades the retained zeros to all original mixed zeros. Undoing the fixed on-site Hadamards sends $\operatorname{vec}(U)/16$ back to the literal physical basis, preserving its sector equation under the basis identification and its flat cuts. This direction requires no determinant maximality. It proves C1.

**Exactly what remains.** Decide whether the 299,140 $q_w(V)=0$ and the 16,384 real Cayley equations have a common real zero with $H$ reconstructed from the 8,177 free coordinates and $3840/17\le\operatorname{tr}H^2\le65280$. Eliminating the unique $V$ recovers precisely the reviewed real chart system (the common cleared denominator $|\det(I-iH)|^2$ is strictly positive). This proof supplies neither an infeasibility certificate nor a common zero. No numerical claim is used.

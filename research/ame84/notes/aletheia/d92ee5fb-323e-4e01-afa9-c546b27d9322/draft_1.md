# L3: a compact rational gauge, an exact row census, and a certified excluded region

**Status: L3 is open. No AME(8,4) state or full-slice infeasibility certificate is reported.** For the literal character $-i$, the *whole* L2 feasibility problem is equivalent, up to lossless local basis changes, to **299,140 explicitly generated real polynomial zero tests in 8,177 real variables** on a bounded ellipsoid intersected with the complement of a smaller one. There are no unitary equations or square-root coefficients in that formulation. The row count is not a claim of linear or algebraic independence.

A positive bound that *is* certified: throughout the full-dimensional part of the Cayley chart with $\operatorname{tr}H^2\le128$, the single mixed cut $0127$ has error at least $247/(9\sqrt{255})$. In fact any AME solution must have $\operatorname{tr}H^2\ge3840/17$. The certified region does **not** cover the residual search space. In contrast, the analogous four-qubit control closes with a two-polynomial Bézout identity. Sections 1–3 define the target system; §4 proves the shell and bound, §5 distinguishes the controls, and §6 gives replay instructions.

## 1. Which symmetries actually reduce the problem?

Use the reviewed L1–L2 conventions: half orders $A=(0,4,2,6)$, $B=(1,3,7,5)$, $D=Z\otimes I$ at an initial site, $T=R\otimes R$, $n=256$, and $\psi=\operatorname{vec}(U)/16$. Rows of the flattening are $A$. The half equation is $RUR^{-1}=-iU$. For a unitary $U$, mixed Pauli expectations are $\operatorname{tr}(U^\dagger P U Q^{\mathsf T})/256$; one-sided nonidentity expectations vanish. It suffices to test the 12 mixed cut orbits of L2. We use both purity/complement equivalence and cyclic covariance; neither gives equality of arbitrary individual expectations on complementary sides.

**Pauli reduction.** Pack a Hermitian Pauli as $(x,z)$, $i^{|x\cap z|}X^x Z^z$, with two bits per site. Put $g=\mathtt{0xAAAA}$ (high bit at each of eight sites), so $T^4=Z^g$ and $Z^g\psi=\psi$. In the original basis:

1. If $|x\cap g|$ is odd, the expectation is identically zero. Otherwise multiplication by $Z^g$ identifies $(x,z)$ with $(x,z\oplus g)$, with sign $(-1)^{|x\cap z\cap g|-|x\cap g|/2}$.
2. Conjugation by $T$ rotates both labels simultaneously and contributes $-1$ for each high $X$ bit landing on either initial site (counted modulo two). After four turns the sign is positive on the commuting labels. These rotations and multiplication by $Z^g$ commute on the signed tests.
3. If one signed orbit reaches both signs of the same operator, its expectation is identically zero. If it reaches a nonidentity one-sided string, unitarity kills it. Otherwise retain just one unsigned label per orbit that meets the L2 list. A retained label can itself have weight greater than four; its zero test then equals an original test up to sign. No positive orbit is erroneously set to zero.

`pauli_rows.py` enumerates **all** supported nonidentity mixed tests (not only full-weight strings). Measured before the control solve:

| Stage | Count |
|---|---:|
| Original 12 L2 lists, with repetitions | 765,900 |
| Occurrences commuting with $Z^g$ | 382,956 |
| After the one-sided and signed-zero tests | 382,732 |
| Distinct retained labels | **299,140** |

Using either orientation of each cut gives the same count in all $2^{12}=4096$ choices, not necessarily the same labels. The union using *both* orientations has 451,012 labels and is unnecessary. A second scalar implementation compares complete signed-orbit classes on three different cuts. §5 tests the reduced lists on an actual target-sized tensor.

**Reflection versus invariance.** The dihedral LU lifts and 13 Pauli stabilizers in `../36426e0b-0034-4477-afa5-8711502fdc9b` belong to a *specific ray*. They do not justify identifying its reflected cuts, or projecting to its four-dimensional code chart, for an arbitrary $U$. A valid sector symmetry is reversal of the four positions on both halves **together with complex conjugation**: the reversal $J:k\mapsto 3-k$ on a half satisfies $JRJ^{-1}=R^{-1}$ (it moves the twisted edge to the inverse edge), and conjugation reverses the character again. It maps one feasible state to another, not necessarily to itself. Likewise an independent shift $R$ on $A$ commutes with $T$ and permutes the simultaneous cut tests. There is a concrete benefit: the round-1 candidate ten-orbit sets are **isomorphic feasibility problems**. Their common eight members are permuted among themselves, and the relative shift sends $\{0134,0367\}$ to $\{0145,0136\}$ (`pauli_rows.py`). Infeasibility of either ten-set suffices; feasibility of either ten-set does not give a common solution of their union.

## 2. A single rational chart suffices up to local symmetry

Work now after an on-site Hadamard on each **high** bit. This is a fixed change of basis, not an assumption about the state. $R$ becomes an ordinary permutation: move site $k$ to $k+1$ cyclically and flip the high bit at destination 0. $R^4$ flips all four high bits and fixes no word. Every half-word orbit therefore has length 8. Write the 32 orbits as $(a,t)$, $a=0,\ldots,31$, $t\in\mathbb Z/8$, starting at each least unused word. Eight 32-dimensional Fourier blocks are exactly L1; there is no need to evaluate an eighth root of unity to store their Hermitian centralizer.

Fix the following Gaussian monomial reference $U_0$ in this basis. Split each half-word into its even-position pair $u$ (positions 0,2) and odd-position pair $v$ (1,3), least significant site first in each. Let $s$ swap the two digits and flip the high bit of the new digit 0. On its four length-four orbits set $e(s^tu_{\min})=t$. The permutation $f$ exchanges $s^t0$ and $s^t1$ for $0\le t<4$, fixing the remaining digits-pairs. The two-pair notation for $U_0$ is

$$
|u,v\rangle\longmapsto i^{e(u)+e(v)}|f(u),f(v)\rangle .
$$

Here $R:(u,v)\mapsto(sv,u)$, so $R U_0 R^{-1}=-iU_0$. `cayley.py` independently checks destinations and phases on all 256 words. The normalized Choi tensor of $U_0$ is a product **across cut 0127**, which groups the even positions of both halves against the odd positions. The script checks this also from all nonzero entries of that flattening: its support is a $16\times16$ rectangle in the $256\times256$ matrix, and every phase minor factors.

Any allowed unitary is $U_0 V$ with $V$ commuting with $R$. Write $H=H^\dagger$, $[H,R]=0$, and

$$
A=I-iH,\qquad B=I+iH,\qquad V=BA^{-1}.
$$

Plain Cayley coordinates would miss unitaries with eigenvalue $-1$. The following gauge handles that problem **and** removes 15 variables, without discarding singular strata of the feasible set.

Let $\mathcal K$ consist of repeated on-site $K^{\otimes4}$ where $K$ commutes with the high-bit $X$ in this basis. This is a compact group (on-site group $U(2)\times U(2)$). Both left and right multiplication of $U$ by such a matrix preserve the slice and AME: these are local product unitaries on the two halves, with transpose on the right in tensor notation. The transpose causes no restriction on the group since $X$ is real. Globally optimize **only for the existence proof of a gauge**, not as a numerical step: on this compact left/right orbit choose a point maximizing $|\det(I+U_0^\dagger U)|$. Its maximum is nonzero: a global phase is available, and $\det(I+zV)$ has constant coefficient one. This point has a finite Hermitian Cayley inverse.

For Hermitian right generator $K$ and $V(t)=V e^{itK}$ the derivative of the log-modulus at 0 is

$$
\operatorname{Re}\operatorname{tr}((I+V)^{-1}V iK)
=-\tfrac12\operatorname{tr}(HK),
$$

because $(I+V)^{-1}V=(I+iH)/2$. The left generators have the same formula by cyclicity, with $K$ conjugated by $U_0$. Thus $H$ is Hilbert–Schmidt orthogonal to the real span of $I$, the seven collective nonidentity Hermitian Pauli generators $\sum_j P_j$ for $[P,X_{\rm high}]=0$, and their seven $U_0^\dagger(\cdot)U_0$ conjugates. These conditions are **linear** in $H$. We need not enforce maximality itself: every feasible orbit has such a representative, and conversely every zero of L2 in the chart is a physical feasible point.

More explicitly, $H_{(a,t),(b,t+d)}=h_{abd}$ and $h_{ba,-d}=\overline{h_{abd}}$. `cayley.py:gauge` orders triples lexicographically, keeps the smaller of a triple and its conjugate partner, uses real then imaginary coordinates, and only a real coordinate at the 64 self-paired triples. There are 8,192 real coordinates before gauging. The integer gauge matrix (a common factor of 8 omitted from each trace) has 840 nonzero entries; the script exhibits a $15\times15$ minor **of determinant 65,536**. Solve for precisely those 15 pivots over $\mathbb Q$. This leaves **8,177** free real coordinates. This is a surjective gauge for the decision problem, not an assertion of a unique representative or a free group action at every point.

**Uniform compactness.** At the chosen maximum, the normalized function

$$
p(t)=e^{-int/2}\det(I+e^{it}V)/\det(I+V)
$$

is a real trigonometric polynomial of degree at most $d=n/2$, with $p(0)=1$, $|p(t)|\le1$. In fact each eigenphase $\theta$ contributes $\cos((t+\theta)/2)/\cos(\theta/2)$. The eigenvalues of $H$ are $\tan(\theta/2)$. Global phase stationarity yields $p'(0)=0$ and hence
$-p''(0)=(n+\operatorname{tr}H^2)/4$ from the logarithmic derivative. For completeness, symmetrizing $p$ in $t$ gives $P(\cos t)$, $P(1)=1$, $|P|\le1$ on $[-1,1]$. At nodes $\cos(k\pi/d)$ the Lagrange basis derivatives at 1 have signs $(-1)^k$ (differentiate the factor $x-1$ for $k>0$; for $k=0$ the derivative is positive). Thus $P'(1)\le\sum_k|\ell'_k(1)|=T'_d(1)=d^2$ by interpolation of the Chebyshev polynomial. This proves

$$
\operatorname{tr}H^2\ \le\ n(n-1)=65280.
$$

In the script's real coordinates it is just the ellipsoid $8\sum_\ell m_\ell h_\ell^2\le65280$, with $m_\ell=1$ on the self-paired entries and 2 otherwise (including each Cartesian component separately). Pivot substitution preserves compactness. No unbounded-chart or exceptional-eigenvalue gap remains.

## 3. Precisely specified polynomial tests

Use the 8,177 free coordinates of §2. Reconstruct $H$ by the rational linear pivot formulas (`lift_linear`, `hermitian`). Form the matrix polynomial

$$
N=U_0 (I+iH)\operatorname{adj}(I-iH).
$$

For each retained physical Pauli $w$, let $(x,z)$ be its masks **after swapping the high-bit $x,z$ at each site** to move into the Hadamard basis; omit the common sign from high-bit $Y$ if only testing zero. Split masks into 8-bit $A,B$ parts. Impose

$$
i^{|x\cap z|}\sum_{a,b=0}^{255}(-1)^{|a\cap z_A|+|b\cap z_B|}
\overline{N_{a\oplus x_A,b\oplus x_B}}\,N_{a,b}=0.
$$

This is the Choi-vector expectation times $256|\det(I-iH)|^2$, up to the indicated Pauli sign. It already encodes the computational-basis transpose in L2. It is real by Hermiticity. All entries use only $\mathbb Q(i)$ and conjugation of coefficients in real variables, so each left side has **rational coefficients** and degree at most 512. The common denominator cannot vanish on real points because $H$ is Hermitian. `row_value` gives the finite sum *including* the sign. `pauli_rows.py --emit` can write the 299,140 packed labels in sorted order. This specifies the equations as arithmetic circuits; no claim that expanding 299,140 degree-512 polynomials is tractable. Over a complexified ideal one must saturate by the denominators (or adjoin inverse variables); mere denominator clearing is justified here for **real** feasibility.

## 4. A certified mixed-cut exclusion on a full-dimensional region

Put $r=\operatorname{tr}H^2/256$ and write $\psi_0=a\otimes b$ across cut $C=0127$ for the **unit** reference tensor of §2. Its overlap with the candidate is $\operatorname{tr}(V)/256$. For eigenvalues $h_j$ of $H$,

$$
\operatorname{Re}\operatorname{tr}(V)/256
=1-\tfrac{2}{256}\sum_j\frac{h_j^2}{1+h_j^2}
\ \ge\ \frac{1-r}{1+r},
$$

by concavity of $s/(1+s)$ for $s\ge0$. If $r\le1$, the right side is nonnegative. By projection onto $a$ on side $C$,
$\langle a|\rho_C|a\rangle\ge|\langle\psi_0|\psi\rangle|^2\ge((1-r)/(1+r))^2$. For the traceless difference of $\rho_C$ from $I/256$, Cauchy–Schwarz against $|a\rangle\langle a|-I/256$ gives

$$
e_C=16\|\rho_C-I/256\|_F
\ \ge\ \frac{256((1-r)/(1+r))^2-1}{\sqrt{255}}\qquad(0\le r\le1).
$$

At $H=0$ this is exact. In particular **$r\le1/2$ implies $e_{0127}\ge247/(9\sqrt{255})>0$**. Exact flatness forces $r\ge15/17$ (also true trivially if $r>1$). The calculation uses one reference of Schmidt rank one; it does not assert that a general sector member factors, nor that the cut itself is globally infeasible. The equivalent remaining semialgebraic system is §3 with

$$
\boxed{\quad 3840/17\ \le\ \operatorname{tr}H^2\ \le\ 65280.\quad}
$$

The upper bound is needed only for a suitable representative, the lower bound for *every* feasible finite chart point. Nothing here proves that the inner shell boundary, or the larger remaining shell, is infeasible.

## 5. Controls and provenance

* **Known infeasible, entire smaller slice.** Use two qubit sites per half instead of four ququarts, the analogous twisted swap on each half, and the same character $-i$. The new cyclic coordinate grid is $1\times4$; the exact gauge has rank 3 and leaves one real $h$, $H^2=h^2 I$. Clearing $1+h^2$, both physical mixed Gram residuals, independently cross-checked against the supported Pauli expectations, give the two monic polynomials $p=h^3-h$ and $q=h^4-6h^2+1$. The exact rational saturated Gröbner basis is $[1]$. An even shorter check is $(5h^3-29h)p+(4-5h^2)q=4$. **This certificate is only for the four-qubit control.**
* **Feasible target-size subsystem; nonzero full-system residual.** `target_control.py` uses the 30-bit graph record for the sole failure `0127` from `L3/transport_verify_r1.out`. It independently reconstructs the quadratic phase, checks the signed twist on all 65,536 words, and conjugates the physical $D$ axes to $X_{\rm low}$ and $Y_{\rm low}Z_{\rm high}$ by two explicit repeated local Cliffords. For a graph with adjacency $\Gamma$, a Pauli has nonzero expectation iff $z=\Gamma x$: translating the graph phase and summing leaves the character of $z+\Gamma x$. Exactly **15** of our 299,140 retained rows are nonzero, all on `0127`; the other 11 mixed orbits pass jointly. Independent binary cross ranks give exactly 34 flat physical cuts and rank four over $\mathbb F_2$ on `0127` (Schmidt rank 16, squared error 15). Thus the reduced test handles both exact zeros and the deliberate omission of the only bad orbit without manufacturing an AME. `cayley.py` also reconstructs a nonzero rational target chart point and checks its exact monomial unitarity, phase and gauge.
* **Prior material.** The board brief and `prior_work_board.md` are context, not proof. The reviewed Aletheia line, stabilizer-chart results and 512-word branch impose no symmetry or support restriction here. The round-1 $\mathbb C[R]$ transport Gram archive has shape $(5,8,8)$; the review gives a feasibility witness for that relaxation. Neither that array nor an SDP status is used in this reduction. The round-1 graph controls motivate the choice in the preceding bullet. No SDP implementation or solver was used.

## 6. Reproduction and remaining gap

From this directory (one foreground process at a time; NumPy and SymPy):

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
$env:OPENBLAS_NUM_THREADS = '1'
& $py -B .\pauli_rows.py
& $py -B .\cayley.py
& $py -B .\target_control.py
```

The three `.out` files record the runs. All enumerations, rank checks, polynomial identities and comparisons reported here are integer/rational; the regional inequality is analytic with an explicitly verified Gaussian-integer reference. **Open:** determine whether the rational zero tests have a common real point in the boxed shell. There is neither a target Gröbner/SOS refutation nor a rigorous positive bound on that shell. L4 therefore cannot transfer a positive margin to all of $V=\ker(T+iI)$, and no L1–L4 no-go is assembled.

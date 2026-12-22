# C3: complex search, a degree obstruction and twelve fiber-chart exclusions

**Decision: still open.** No common complex zero was found. I also do not have a certificate of $1\in\mathcal R$. In particular there is no evidence here that C3 *requires* positivity. Three more specific results:

* **Numerical.** Full twisted and unrestricted complex Gauss–Newton runs did not reach a zero. Five independent random starts on $(4,3)$ did. The complexification of $(7,2)$ is **empty, proved** below without Hermiticity.
* **Proved.** For **every** $m\ge3$ there is a bundled insertion on $m$ pairs not in the span of **all** relations on at most $m$ pairs. This holds even for a cycle-preserving insertion. **Computer-assisted exact:** sparse rank deficits at the top degree are at least 34, 53, 72, 91, 110, 129 at bounds 3 through 8. The target degree moves with the bound. This is *not* a barrier to using more pairs than the target, or to a scalar certificate.
* **Computer-assisted exact.** At each of the twelve previously exhibited partial graph witnesses, allow **arbitrary independent complex reweighting of every high-bit fiber of the ket**, with the dual initially unrestricted. None solves the cut system, even dropping the turn equations. In six nontrivial charts the one-pair test misses by one target dimension, whereas two pairs suffice in chart coordinates. There is also a short signed three-pair proof. This is not an assumption that all solutions have that form.

## 1. Problem, inputs and conventions

I use the reviewed [structural plan](../../qed/c3-structural-8e60bbc6/plan.md) and its S1/S2 rules. In physical order, $\pi=(0\,4\,2\,6)(1\,3\,7\,5)$ moves content forward and $T=D_0D_1 P_\pi$ applies $D=\operatorname{diag}(1,1,-1,-1)$ at the destinations. The ideal $J$ asks for independent arrays

$$
TX=-iX,\quad TY=iY,\quad F_C(X) F_C(Y)^{\mathsf T}=I/256,\qquad |C|=4 .
$$

$F_C$ puts $C$ in the rows. One orientation of each square split suffices by invertibility. Write $b=Y^{\mathsf T}X$; then $b=1$. I use the [reviewed S3 round-one criterion](../../qed/c3-structural-8e60bbc6/S3/proof_gpt63astra_r1.md) and the [round-two bundled family](../../qed/c3-structural-8e60bbc6/S3/proof_gpt63astra_r2.md), §2.3. S3 is equivalent both to $Z(J)=\varnothing$ and to $\mathcal B_{\{0,1\}}\subseteq\mathcal R$. In a bundle three kets have every outgoing wire projected by $E_+=(I+D)/2$ and the three destinations at each of sites 0 and 1 are permuted by the **same** permutation, with its sign. Graph calculations below pack sites in cycle order $(0,4,2,6;1,3,7,5)$ with position 0 least significant. Thus physical sites $0,1$ have mask $17$.

The [board summary](../../prior_work_board.md), [saved brief](../../board_prior_notes_2026-12-10.txt), [findings](../../findings.md) and reviewed LP/Gram drafts are useful scope checks: graph-only exclusions, diagonal moment witnesses and floating search floors do not settle $J$. I do not impose conjugation, a gauge chart on $X$, or an SDP. The numerical seed is from [36426e0b](../36426e0b-0034-4477-afa5-8711502fdc9b/draft_1.md); the graph inputs in §4 are from the separate L3 transport verifier, not any SDP solution.

## 2. Task A

### Complex LM (numerical)

[`complex_lm.py`](complex_lm.py) uses a complex orthonormal orbit matrix $U$ and $X=Ux$, $Y=\overline U y$ (identity matrices in the unrestricted runs). On every word orbit the ket recurrence is $u_{\pi w}=i\,d(\pi w)u_w$, with the destination sign $d$. Keep consistent orbits, including the 64 of length two: 8,192 complex coordinates on **each** side. $T^4=D^{\otimes8}$ allows two parity blocks of order 128 per split. I used 13 representatives under rotation and complement, weighted by number of unordered splits. Rotation preserves the residual norm; **complement need not** off the Hermitian slice. Only the zero sets agree. Every endpoint was rescored in the full physical array on all 70 oriented cuts.

For $A=F_C(X)$, $B=F_C(Y)$ and $D_c=d^{\lfloor n/2\rfloor}$ the residual is $R=D_c AB^{\mathsf T}-I$, with error $e=\|R\|_F/\sqrt{D_c}$. Minimize weighted mean $e^2$. The derivative is $D_c(\dot A B^{\mathsf T}+A\dot B^{\mathsf T})$. Its complex adjoint, applied to $W$, gives $D_c(W\overline B,W^{\mathsf T}\overline A)$ before inverse flattening and basis pullback. Conjugation here is only the least-squares metric. Project the damped normal equations onto $\dot x^{\mathsf T}y+x^{\mathsf T}\dot y=0$, use truncated conjugate gradients, retract by dividing both vectors by $\sqrt{x^{\mathsf T}y}$ and balance their norms by reciprocal positive scaling. Adapt damping by actual/predicted reduction. The gauge preserves existence, not each representative. [Checks](checks.out): relative directional errors below $4\cdot10^{-12}$ and adjoint discrepancies below $2\cdot10^{-16}$, with independent uncompressed block checks.

| Run | Starts | Outer cap / inner CG | Endpoint RMS $e$ across orientations | Maximum $e$ |
|---|---:|---:|---:|---:|
| [Twisted](twist.out), independent complex Gaussians | 8 | 36 / 2 | 0.7560–0.7579 | 0.7595–0.7706 |
| Twisted, random ket and perturbed conjugate dual | 6 | 36 / 2 | 0.7547–0.7565 | 0.7585–0.7676 |
| Twisted, independent perturbations of $(\psi_*,\bar\psi_*)$ | 6 | 52 / 3 | 0.29277002 | 1.00000000 |
| [Unrestricted](free.out), independent, perturbed conjugate, perturbed star | 3 | 20–22 / 1 | 0.29286–0.80518 | 0.7934–0.9999 |
| [Ternary four-party](controls.out), independent | 5 | 100 / 10 | $\le1.53\cdot10^{-14}$ | $\le2.68\cdot10^{-14}$ |
| Ternary MDS dual pair, shear and noise 0, .05, .3 | 3 | 55 / 12 | $\le8.76\cdot10^{-15}$ | $\le1.14\cdot10^{-14}$ |
| Seven qubits, independent | 3 | 100 / 6 | 0.2547–0.2740 | 0.3969–0.7077 |

Logs include seed, noise, accepted count, starting and ending compressed scores, $|b-1|$, $\|Y-\bar X\|$, RMS, maximum $e$ and maximum absolute entry of $R$. Noise is an independent complex unit direction times the stated magnitude before gauge normalization. The star starts initially have noise .001, .03, .1, .3, .7 and 2. Their RMS ended near $\sqrt{3/35}$ **at the expense of** the worst cut; this is not a minimax improvement. The independent target runs moved toward the Hermitian slice but did not impose it. On the ternary random positives, final $\|Y-\bar X\|$ ranged from 0.73 to 1.93. No eight-party point merited extended-precision refinement. The free problem did not provide a zero for continuation; lack of a hit is not an emptiness test for either problem. A small residual alone would not prove existence either.

### Controls (proved)

In the ternary case put $X=Y=1/3$ on $(a,b,a+b,a+2b)$ over $\mathbb F_3$, zero elsewhere. Every two-coordinate projection is bijective. Transform one leg by the shear in the script and the dual by its inverse transpose; this gives an exact non-Hermitian solution before noise.

For seven qubits, here is the bilinear version of the Huber–Gühne–Siewert trick in [literature_tricks.md](../../literature_tricks.md), independent of the prior [617-relation check](../../qed/c3-structural-8e60bbc6/S3/proof_claudeopus55_r2.md). Suppose all three-site marginals of $XY^{\mathsf T}$ equal $I/8$. On $k=4,5$ sites write $\rho=F(X)F(Y)^{\mathsf T}$. By the complementary marginal, $F(Y)^{\mathsf T}F(X)=2^{k-7}I$, so $\rho^2=2^{k-7}\rho$ and $\rho X=2^{k-7}X$ (identity on the complement understood). On a fixed five-set write $32\rho=I+A+B$ with $A$ the sum of the five weight-four Pauli components and $B$ the weight-five component; lower weights vanish. Each four-site reduction gives $(I+A_j)X=2X$, hence $AX=5X$ and $BX=2X$. The linear anti-automorphism $M\mapsto \sigma_y^{\otimes5}M^{\mathsf T}\sigma_y^{\otimes5}$ fixes $A$ and negates $B$. Take the odd part of $(I+A+B)^2=8(I+A+B)$ to get $AB+BA=6B$. Acting on $X$ now gives $20X=12X$, impossible since $b=1$. No positivity is needed, and the qubit parity rule has not been transplanted to ququart weights.

## 3. Task B: full-system top-degree obstruction

**Proved.** Let $\mathcal R_{\le m}$ be the span of instances using at most $m$ pairs. On diagrams up to size $m$ use the linear map

$$
G\longmapsto b^{m-|G|}\operatorname{poly}(G)(X,Y),
$$

where $|G|$ counts pairs. To kill $\mathcal R_{\le m}$ it suffices to impose the turns and the homogeneous cuts $F_C(X)F_C(Y)^{\mathsf T}=bI/256$. Indeed the sewing splice has one fewer pair, acquiring exactly the factor $b$; the same holds for partial traces. Rotations, rank-two alternation and loops are unchanged. Now **allow $b=0$**. This kills all lower-degree diagrams, including the empty diagram; it is not evaluation at a point of $J$.

Here is a cycle-preserving example. Apply Hadamard to the high bit at every site so the twist sends $(h,l)$ to $(Rh\oplus17,Rl)$, with $R$ advancing each four-cycle. In this basis take the eight iterates of $(0,53)$ for $X$ with successive coefficients $i^r$, and of $(37,101)$ for $Y$ with coefficients $(-i)^r$, $0\le r<8$. The real orthogonal change of basis preserves bilinear cuts. Distances from the first ket word to the eight bra words are $5,8,5,6,5,8,5,6$; applying the common affine permutation preserves distances. No four matched sites exist, hence every homogeneous cut vanishes and $b=0$.

After undoing the Hadamards and projecting all high bits to zero, the four distinct low words of $X$ are $53,106,197,154$, with amplitudes $i^r/8$ (the fourth turn repeats the low word). They are distinct both on mask 17 and on its complement. The projected $Y$ is their conjugate shifted by one position in the second cycle alone. Close every ket to its own bra through that shift and project each wire by $E_+$. The two-site transition matrix on mask 17 is $M=I_4/64$. Alternating the three copies of that bundle gives

$$
(\operatorname{tr}M)^3-3\operatorname{tr}(M)\operatorname{tr}(M^2)+2\operatorname{tr}(M^3)
=24/64^3\ne0.
$$

Attach $m-3$ more such projected pairs, each contributing $1/16$. Expanding their projectors gives a linear combination of allowed closures. At least one size-$m$ closure is therefore outside $\mathcal R_{\le m}$. This prevents a proof by a size-preserving replacement of the bundle in every closure.

**Computer-assisted exact rank search.** [`leading.py`](leading.py), [output](leading.out), uses a second, larger polynomial test space in the original diagonal basis. Only the all-zero high fiber is used. Take $X$ on the binary radius-two ball about the first cycle's indicator and $Y$ on the radius-one ball about the second cycle's indicator. Distances across supports are at least $8-2-1=5$. Assign an independent indeterminate to each length-four orbit, extending by the character; discard shorter orbits. There are eight ket and two bra variables. Consequently **every** relation column at size bound $m$ maps to zero. A rank-$r$ image of target columns proves at least $r$ independent missing directions in the original rational span. I eliminated sparse monomial images modulo 65537 with $i\mapsto256$. A nonzero minor there is nonzero over $\mathbb Q(i)$ since the images have Gaussian integer coefficients. This is a lower bound by a projection annihilating the entire relation space, *not* an inference from generic modular nonmembership.

| Pair bound and target size | Closures tested at this step | Image monomials | Rank deficit at least |
|---:|---:|---:|---:|
| 3 | 1,536 | 38 | 34 |
| 4 | 68 | 58 | 53 |
| 5 | 106 | 78 | 72 |
| 6 | 144 | 98 | 91 |
| 7 | 182 | 118 | 110 |
| 8 | 220 | 138 | 129 |

At size three use one explicit port permutation plus 1,535 seeded permutations. At each next size multiply independent previous targets by a basis selected from all $8!$ one-pair permutations (image rank two). The script also checks a concrete size-three value $1$ by direct Gaussian integer summation. **Limitation:** these are deficits for different size-$m$ targets, not for the size-three targets padded by $b^{m-3}$. At any positive padding the whole test vanishes. In particular this does not imply a lower bound of nine for a scalar certificate.

## 4. Exact bounded search on high-fiber charts

**Claim (computer-assisted exact).** Let $g$ be any of the twelve graph states of [`transport_verify_r1.py`](../../qed/twisted-44-nogo-96644ba6/L3/transport_verify_r1.py) with its specified two repeated Pauli frames of power 3. Apply repeated one-site basis changes so the signed twist Paulis become $D$. Let $\Pi_j$ project the high bits to string $j$. No ket in $\operatorname{span}_{\mathbb C}\{\Pi_j g\}$ has any bilinear dual satisfying all cuts, even if neither character equation is imposed. In ten cases the span has dimension 128. This permits continuous nonunitary changes of the relative fiber amplitudes; no phase alphabet is imposed.

### Reduction (proved)

Each such $g$ has even high parity by $T^4$. At a solution with this ket support, the fiber pairings $Y^{\mathsf T}\Pi_j X$ must all equal $1/128$ for $j$ in the even group $E$. Indeed every nonconstant character there has a representative of site weight 1 through 4, so all its coefficients vanish by flatness. In particular a missing fiber is fatal.

Use graph-frame Pauli labels $(u,\Gamma u)$ for the stabilizers $G_u$, choosing phases so $G_u g=g$. The formula follows by differencing the binary quadratic defining the graph amplitudes. Write $D(s)$ for a product of the signed onsite twist Paulis. Let $\delta(u)$ mark the sites where $G_u$ anticommutes with $D$; it is exactly the shift of the high string under $G_u$. Its image is contained in $E$. If smaller, some nontrivial character of $E$ annihilates the image. Its $D(s)$ commutes with the entire stabilizer and is scalar on $g$ (a commuting label $(v,w)$ has $w=\Gamma v$). Hence some fibers are absent. Otherwise $G_u$ acts transitively on all 128 fibers, which have equal squared norm $1/128$.

For the surjective cases the subgroup with $\delta=0$ has binary dimension nine. Its common fixed space has dimension $2^{16-9}=128$ by the trace of the averaging projector, and is exactly the fiber span. It fixes $X$. Every such product of onsite Paulis preserves the cut equations when applied contragrediently to $Y$. **The dual is unique** by any invertible square flattening. Thus it is fixed by the dual subgroup, so it lies in the conjugate fiber span. Write

$$
X=\sum_{j\in E} a_j\Pi_j g,\qquad
Y=\sum_{j\in E} c_j\overline{\Pi_j g},\qquad b=128^{-1}\sum_j a_j c_j .
$$

Use addition in $E$ (XOR), and represent its characters by $s=0,\ldots,127$. A nonidentity Pauli of site weight at most four yields a nontrivial polynomial only if its label equals $G_uD(s)$ up to phase. Indeed, expand a fiber projector in the $D(s)$, and use that any Pauli outside the graph stabilizer has zero expectation by anticommutation. For such a label the polynomial, up to a nonzero scalar, is

$$
L_{t,s}=\sum_{j\in E}(-1)^{s\cdot j}a_jc_{j+t},\qquad t=\delta(u).
$$

The forbidden set $F_t$ consists of those $s$ for which some such label has weight 1 through 4. These rows are independent by Fourier inversion separately on each displacement. They are exactly the homogeneous cut equations on this chart, since the nonidentity Paulis span the traceless operators on each cut. In particular $a_j c_j=b$ modulo these equations. If $0\in F_0$ then $b=0$ already.

### Exact sparse elimination

[`fiber_chart.py`](fiber_chart.py) with [output](fiber_chart.out) computes $F_t$ by enumerating all $2^{16}$ stabilizer labels and 128 masks, using integer bit counts. `0127,0235` lack fibers. `0123,0126,0147,0236` have $0\in F_0$. For each of the **other six** charts:

| Bound | Block tested | Rank | Increase on appending target |
|---|---|---:|---:|
| 1 | all 16,384 bilinear monomials | 3,935 | 1 for $b$ |
| 2 | 8,256 invariant two-pair monomials | 3,786 | 0 for $b^2$ |

Here the size-two calculation is **over the rationals**, not a numerical rank. Average under simultaneous translations of the fiber indices and simultaneous character signs on both arrays. These actions preserve each generator up to sign and fix $b^2$; they do not restrict a hypothetical solution. The invariant orbit sums are

$$
m(k,q)=\sum_i a_i a_{i+k} c_{i+q} c_{i+k+q},\qquad m(k,q)=m(k,q+k).
$$

There are $128+127\cdot64$ sums: the character signs require the four indices to XOR to zero. A multiplier of $L_{q,s}$ must have displacement $q$ and the same translation character, hence is a multiple of $L_{q,s}$ in this block. Its square is $\sum_k(-1)^{s\cdot k}m(k,q)$. The $q=0$ rows identify all $m(k,0)$, so $b^2$ is proportional to $m(0,0)$ modulo these rows. For speed, collapse signed binomial consequences first (rank 2,912), then eliminate the remaining Fourier squares using `Fraction`, pivoting the target last. A pivot at the smallest coordinate $(0,0)$ or an inconsistent sign component containing it certifies membership.

**Short alternative proof at three pairs.** Set $r_t(j)=a_j c_{j+t}$. Whenever all $s\notin F_t$ give the same $\epsilon=(-1)^{s\cdot h}$, Fourier inversion gives $r_t(j)=\epsilon r_t(j+h)$. These are the binomial consequences used above after multiplication by a second $r_t$ and translation averaging. Put $z=t+h$. Multiplication by $a_{j+t}a_{j+z}$ gives

$$
b\,a_j a_{j+z}=\epsilon b\,a_{j+t}a_{j+h}.
$$

For each of the six charts the log supplies **three** triples $(t,h,\epsilon)$ with common $z=119$, XOR of the three $t$'s equal to $z$ or zero, and sign product $-1$. For example `0124` has $(6,113,-1),(48,71,-1),(65,54,-1)$. Following these translations returns to the same unordered pair with negative sign. Thus $b\,a_j a_{j+z}=0$; multiply by $c_j c_{j+z}$ to get $b^3=0$. This is impossible for normalized pairs.

### A fixed bundle and the missing constraints

Consider now the **fixed** three-pair bundle $P$ with the unpermuted closure matching each ket to its own bra at identical sites. In all ten full-fiber charts, the normalized all-zero fiber of $g$ is maximally mixed on physical $0,1$. The script checks this by counting stabilizers: among $\delta=0$ labels exactly two have local factors in $\{I,D\}$ everywhere outside $0,1$, and the same two have this property everywhere. To see why this suffices, expand $gg^\dagger$ as the stabilizer average, project onto high zero, and trace out the six other lows. Anticommuting factors vanish on projection, and on the plus space a commuting local Pauli has zero trace unless it is $I$ or $D$ up to phase (expand $E_+$). Only scalars remain. Thus on these charts

$$
P=\frac{24}{512^3}(a_0 c_0)^3\equiv\frac{24}{512^3} b^3 .
$$

The rank calculation consequently gives a certificate for $P$ at three pairs **in chart coordinates only**. Conversely the four double-orbit witnesses have all 24 of their low-weight violations at **exactly two high flips**, as checked by the histogram in the log. Taking $X=g,Y=\bar g$ gives $P\ne0$ while satisfying the turns and every cut Pauli equation except such two-flip terms. Therefore a certificate for this fixed $P$ using only zero- and four-flip cut equations is impossible **at any padding**, even with all polynomial multipliers. Odd flips vanish by parity. This is one reason a conditional-high-only attack misses information.

## 5. Reproduction and gap

Run from this directory, in the foreground, with the specified Python 3.12 (`-B` prevents caches in imported folders); numerical scripts set one BLAS thread. No external searches or posted results are needed.

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B complex_lm.py check
& $py -B complex_lm.py controls
& $py -B complex_lm.py twist
& $py -B complex_lm.py free
& $py -B leading.py
& $py -B fiber_chart.py
```

**Gap.** The leading testers are at $b=0$. The graph-chart exclusions use additional linear support equations. Neither provides a functional surviving arbitrary padding, nor an unrestricted identity for $b^k$ times a fixed bundled insertion. No full-sector padded Macaulay matrix was solved. A normalized complex point or a certificate valid without the chart restrictions remains necessary to decide S3.

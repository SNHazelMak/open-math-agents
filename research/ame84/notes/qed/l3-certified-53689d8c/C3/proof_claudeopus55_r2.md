# C3, round 2 (claudeopus55): not proved. Exact local rigidity at every known witness

**STATUS: C3 is NOT proved. No counterexample was found.** I have no common zero of $I_0$ or of the full system, and no AME vector, so I saved no `counterexample_*.npy`. I found no global certificate (Positivstellensatz/SOS, Gröbner/Nullstellensatz, interval cover or structural argument) for the C1/C2 system or for any subsystem. This round contributes:

- an exact local analysis at all twelve known near-solutions;
- corrections to my round-1 file;
- a precise list of what is still open.

| § | Result | Label |
|---|---|---|
| 1 | Corrections to `proof_claudeopus55_r1.md` required by `review_claudeopus55_r1.md` | proved / restated scope |
| 2 | **Theorem R.** At each of the twelve exact graph witnesses, the linearised flatness equations of the orbits it satisfies have kernel exactly the 15-dimensional gauge tangent: rank $8177$. | computer-assisted exact (integer arithmetic only); the reduction lemmas are proved |
| 2 | **Corollary R.** Each witness is an isolated point, modulo the residual gauge, of the real solution set of its satisfied system on the literal slice $\mathcal U_{-i}$. | proved from Theorem R |
| 3 | Inclusion-minimal locally rigid orbit sets: four mixed orbits suffice at every witness. The nine-orbit system $I_0\setminus\{c\}$ is rigid at the $c$-witness for six of the eight $c\in E$. At $c=0127$ it has 3 extra first-order directions, and at $c=0235$ it has 2. | computer-assisted exact |
| 4 | One of the 0127 directions integrates exactly to a circle of $I_0\setminus\{0127\}$ solutions. Along it $e^2_{0127}=15$ numerically. The 0235 directions are obstructed at second order. | the circle is proved; the rest is numerical |
| 5 | Trivial quantitative exclusion near the witness orbits; consequences for strategy; exact remaining system | proved / discussion |

Conventions are those of `../plan.md`, `proof_claudeopus55_r1.md` and `../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py`:

- $E=\{0123,0124,0126,0127,0135,0147,0235,0236\}$, $I_0=E\cup\{0134,0367\}$, $I_1=E\cup\{0136,0145\}$.
- $T=D_0D_1\Pi$ with $\mu=-i$.
- $\mathcal U_{-i}$ is the flat slice: vectors of $\ker(T+iI)$ flat on the cycle cut $0246$, equivalently eight $32\times32$ unitary blocks.
- $e_C^2=\|MM^\dagger-I\|_F^2/256$ with $M=16F_C(\psi)$ and $\|\psi\|=1$; equivalently $e_C=16\,\|\rho_S-I/256\|_F$ for a side $S$ of $C$.

---

## 1. Corrections to round 1

The round-1 review found no error in the core arguments; its valid points are adopted as follows.

1. **§1 (degree-two barrier).**
   - "The phase average kills linear polynomials" should read *homogeneous* linear polynomials. The proof only applies $L$ to those, together with constants and squares.
   - The claim "any certificate needs degree $\ge4$" needs one more step, the reviewer's even-average argument. Suppose there is an identity $-1=\sum_ja_jf_j+\sigma_0$ of total degree $\le3$. Since $\sigma_0$ is a sum of squares, it has degree $\le2$. Replace $u$ by $-u$ and average. The twist rows are odd and the quadratic rows are even, so each $a_jf_j$ becomes $a_j^{\pm}f_j$, with $a_j^\pm$ the even or odd part of $a_j$, of total degree $\le2$. This gives a degree-two identity, which Proposition 1 excludes.
   - The barrier concerns the ungauged $U$ presentation only, not the lifted $(H,V)$ shell system.
2. **§3 ($T^2$).** The single generic-vector test is not an operator identity check. It is superseded by an exhaustive signed check on all $4^8$ basis words, `orbits_claudeopus55_r2.py` item 5 (output `orbits_claudeopus55_r2.out`). That check gives $T^2=\prod_{(a,b)}D_a\mathrm{SWAP}_{ab}$ over the $\Pi^2$-pairs $\{0,2\},\{4,6\},\{1,7\},\{3,5\}$, with $D$ on $0,4,1,3$. The review's independent checker does the same.
3. **§3 (hitting sets), scope.**
   - "Any infeasible subsystem must use all of $E$ and two opposite side-exchanging orbits" refers to systems of **whole physical cut orbits** on the ungauged block-unitary slice.
   - It does not say which individual Pauli rows an arbitrary lifted certificate must contain.
   - It does not transfer the witnesses to the C1 shell or the full-group C2 comparisons: a witness failing $0127$ need not satisfy the C1 lower-shell bound.
4. **§5 (numerics).**
   - 26 distinct (start, control) pairs were run, not 28: two $0127$ controls were not run.
   - Four distinct pairs fell below $10^{-17}$, or five counting seed repeats.
   - The probability estimate $(6/7)^{14}$ is withdrawn; there is no independence model behind it.
   - The published replay values (e.g. $2.8613$ and $2.9036$ for the $0123$ start) supersede mine.
   - Chart-coordinate gradient norms differ from manifold norms by a factor of two.
   - None of the stopping data certifies stationarity.

The round-1 numerical table remains weak evidence only. Theorem R below makes exact the round-1 observation that controls reach zeros only from nearby starts: every known zero is locally isolated.

---

## 2. Theorem R: infinitesimal rigidity at the twelve exact witnesses

### 2.1 Frame and slice (proved)

Take one of the twelve archived graph records (`transport_verify_r1.py`: `SINGLES`, `PAIRS`). Work on 16 qubits. Cycle position $k$ holds site `LABELS[k]`, qubit $2k$ is its low bit and $2k+1$ its high bit. The half $A$ is bits $0..7$ and $B$ is bits $8..15$.

**The witness and its twist.**

- The witness is $\varphi(x)=(-1)^{q(x)+v\cdot x}$. Here $q(x)=\sum_{i<j}\Gamma_{ij}x_ix_j$ is the graph form, and $v$ comes from `twist(rows,q,3)`.
- Let $\Pi|x\rangle=|\pi(x)\rangle$ (content of position $k$ moves to $k+1$ in each cycle). The script finds by exhaustive integer search all signed Paulis $L$ on the qubits of positions $0$ and $4$ with $L\Pi\varphi=-i\varphi$.
- In every case $L$ is Hermitian with a non-identity factor at each site. As in round 1, §2, an on-site unitary $K=K_A^{\otimes4}\otimes K_B^{\otimes4}$ maps $T':=L\Pi$ to $T$ and $\varphi$ to a literal witness in $\mathcal U_{-i}$.
- $K$ commutes with the site permutation and preserves every cut spectrum. Everything below transfers through $K$, so I work with $T'=T'_A\otimes T'_B$, where $T'_A=L_A\Pi_A$.

**Lemma 1 (slice and tangent).**

- The $T'$-slice through $\varphi$ is $\mathcal S=\{(W\otimes I)\varphi:\ W\in U(256),\ [W,T'_A]=0\}$.
- Its tangent space at $\varphi$ is $\{iH\varphi:\ H=H^\dagger,\ [H,T'_A]=0\}$.
- The map $H\mapsto iH\varphi$ is injective.

*Proof.*

1. **Twist condition.** If $\psi=(W\otimes I)\varphi$, then $T'\psi=(T'_AWT_A'^{-1}\otimes I)T'\varphi$. This equals $-i\psi$ iff $(T'_AWT_A'^{-1}-W)\otimes I$ kills $\varphi$. The $A|B$ flattening of $\varphi$ is invertible ($0246$ is flat), so this holds iff $[W,T'_A]=0$.
2. **Every slice point arises this way.** Two flat vectors of the sector have unitary flattenings $M,M'$, and $W=M'M^{-1}$ commutes with $T'_A$.
3. **Tangent and injectivity.** Differentiate along $W=e^{itH}$; injectivity follows from the invertibility of $M$.
4. **Dimension.** The commutant is $\bigoplus_j\mathfrak u(32)$, of real dimension $8\cdot32^2=8192$. $\square$

**Commutant basis (computer-assisted exact).** Conjugation by $T'_A$ permutes the Hermitian Paulis on $A$ up to sign. The rule is $X^aZ^b\mapsto(-1)^{L_x\cdot\pi b+L_z\cdot\pi a}X^{\pi a}Z^{\pi b}$, which follows from $\Pi X^aZ^b\Pi^{-1}=X^{\pi a}Z^{\pi b}$.

- The signed orbit sums with trivial accumulated sign form a real basis of the Hermitian commutant: distinct orbits have disjoint supports.
- Orbits with accumulated sign $-1$ contribute nothing.
- The script finds exactly 8192 basis classes for every witness (and 8264 sign-killed orbits), matching Lemma 1.

### 2.2 Linearised flatness at a stabilizer state (proved)

A cut is flat iff $\langle\hat Q\rangle=0$ for every non-identity Hermitian Pauli $\hat Q$ supported on one side $S$. The norm is constant on $\mathcal S$.

- At a flat point, $\delta(MM^\dagger)=0$ and $\delta(M^\dagger M)=0$ are equivalent: with $N=\delta M\,M^{-1}$ both say $N+N^\dagger=0$. So one side suffices.
- On $\ker(T'+iI)$ one has $\rho_{\Pi S}=W\rho_SW^\dagger$ for a fixed unitary $W$. Hence one cut per orbit suffices.
- Along $\delta\psi=iH\varphi$, the derivative is $\delta\langle\hat Q\rangle=i\langle\varphi|[\hat Q,H]|\varphi\rangle$.

**Lemma 2 (closed form).** Write $\|\varphi\|^2=2^{16}$. Then
$$
\langle\varphi|X^xZ^z|\varphi\rangle/2^{16}=[z=\Gamma x]\,(-1)^{q(x)+v\cdot x}.
$$
*Proof.* $\varphi(y)\varphi(y\oplus x)=(-1)^{q(x)+y^{\mathsf T}\Gamma x+v\cdot x}$, because $q(y\oplus x)=q(y)+q(x)+y^{\mathsf T}\Gamma x$ and $\Gamma$ is symmetric with zero diagonal. Summing $(-1)^{z\cdot(y\oplus x)}$ times this over $y$ gives $2^{16}[z=\Gamma x](-1)^{q(x)+v\cdot x}$, since $x^{\mathsf T}\Gamma x=0$. $\square$

Hence a Pauli term $c\,X^aZ^b$ of $H$ contributes to the row $\hat Q=i^{|x\wedge z|}X^xZ^z$ the amount
$$
i^{1+|x\wedge z|}\,c\,\big[(-1)^{z\cdot a}-(-1)^{b\cdot x}\big](-1)^{q(u)+v\cdot u},
\qquad (x\oplus a,\ z\oplus b)=(u,\Gamma u).
$$
It is nonzero only if $X^aZ^b$ and $X^xZ^z$ anticommute. Then $\hat Q$ times the term lies in the stabilizer group, and the contribution is $\pm2$.

**Lemma 3 (one nonzero per row).**

1. Each row has at most one nonzero entry.
2. Every Pauli term on $A$ meets, for a flat side $S$, exactly one row of $S$.
3. The rank of the Jacobian equals the number of basis classes met by a nonzero entry ("hit classes").

*Proof.*

1. **Uniqueness of the column.** Two $A$-supported Paulis $P,P'$ meeting the same row $\hat Q$ have $\hat QP$ and $\hat QP'$ in the stabilizer group up to phase. Then $PP'$ is a stabilizer element supported on $A$. Flatness of $0246$ means no non-identity stabilizer element lives on one side, so $P'\propto P$. Each Pauli lies in at most one class, so the row has at most one nonzero column.
2. **Uniqueness of the row.** For flat $S$, restricting the stabilizer group to the complement of $S$ is a bijection onto all Paulis there. So exactly one stabilizer element $g$ agrees with $P$ off $S$, and $\hat Q\propto gP$ is the unique row of $S$ met by $P$. This also rules out cancellation inside a class.
3. **Rank.** Each nonzero row is a multiple of a coordinate covector $e_c^{\mathsf T}$. The row space is therefore spanned by the hit coordinates. $\square$

### 2.3 Theorem R (computer-assisted exact)

`rigidity_exact_claudeopus55_r2.py` (output `rigidity_exact_claudeopus55_r2.out`, about 5 s per witness) uses Python integers and integer numpy arrays only. For each of the twelve witnesses, with every orbit the witness satisfies (11 orbits for singletons, 10 for pairs) plus $0246$, it checks the following.

1. **Twist search.** The search finds exactly one twist Pauli $L$, which is Hermitian with non-identity site factors.
2. **Flatness tables.** For every cut used, the stabilizer table restricted to the complement is bijective; this is the flatness test.
3. **Cross-check of the closed form.** Lemma 2's closed form is checked against direct dense Gaussian-integer evaluation of $2\operatorname{Re}\langle\varphi|\hat Q(iH\varphi)\rangle/2^{16}$ for random classes and rows, including rows expected to vanish.
4. **Row structure.**
   - Every row has at most one nonzero entry, and that entry is $\pm2$ (asserted).
   - Rows supported on $A$ only or $B$ only vanish, as they must on the slice.
   - $0246$ contributes nothing.
5. **Rank.** Exactly **8177** classes are hit and **15** are not.
6. **Gauge.** The residual gauge consists of on-site $h$ commuting with the twist factor, repeated over a half: 8 generators on $A$ including the identity, and 7 non-identity generators on $B$.
   - The 8 $A$ generators are single coordinates.
   - The 7 $B$ generators are transported to $A$ by $X^aZ^b\varphi=\lambda_u(-1)^{b\cdot u}X^{a\oplus u}Z^{b\oplus\Gamma u}\varphi$, with $u$ the unique stabilizer element whose $B$ part is $(a,b)$. The script asserts that each transported operator is an exact real combination of whole classes.
   - All 15 gauge vectors are supported on the 15 unhit classes, and the $15\times15$ coefficient matrix has rank 15 mod $p=2^{31}-1$, hence over $\mathbb Q$.
   - Independently, the dense tangent vectors $i(\sum_sh^{(s)})\varphi$ have real rank 15 mod $p$.

**Theorem R.** At each of the twelve witnesses, the Jacobian of the flatness equations of its satisfied orbits on the slice has rank $8177=8192-15$. Its kernel is exactly the tangent space of the residual gauge orbit. *(Computer-assisted exact.)*

The number $8177$ coincides with the number of Cayley coordinates of C1. The witness's satisfied system is therefore infinitesimally injective modulo gauge.

**Corollary R (proved from Theorem R).** For each witness $\psi_w=K\varphi$, there is a neighbourhood $N$ of $\psi_w$ in $\mathcal U_{-i}$ in which every simultaneous zero of the satisfied orbits lies in the gauge orbit $\mathcal G\psi_w$.

*Proof.*

1. **Setup.** Let $F$ be the (gauge-invariant, polynomial) flatness map on $\mathcal S$. Let $\mathcal G_{\rm eff}$ be the 15-dimensional effective gauge group, i.e. the 16-dimensional group modulo opposite phases on $A$ and $B$. Its orbit map has injective derivative at $\varphi$ by item 6.
2. **Transversal.** Choose a submanifold $\Sigma\ni\varphi$ of dimension 8177 whose tangent space complements the orbit tangent. By Theorem R, $DF(\varphi)|_{T\Sigma}$ is injective. Taylor's theorem in a chart then gives $\|F(y)\|\ge c\,d(y,\varphi)$ on a small ball of $\Sigma$.
3. **Local diffeomorphism.** The action map $\mathcal G_{\rm eff}\times\Sigma\to\mathcal S$ has bijective derivative at $(e,\varphi)$, so it is a local diffeomorphism.
4. **Conclusion.** A zero $z$ near $\varphi$ is $g\cdot y$ with $y\in\Sigma$ near $\varphi$ and $F(y)=F(z)=0$. Hence $y=\varphi$ and $z\in\mathcal G\varphi$.
5. **Transfer.** Conjugating by $K$ carries the statement to $\mathcal U_{-i}$. $\square$

**Scope.** This is a local statement on the ungauged slice. Its content for C3 is as follows.

- Every known exact partial solution is an isolated point (modulo gauge) of its own system: of an eleven-orbit system for the singletons, and of a feasible ten-orbit control for the pairs.
- No continuation from these points inside their systems is possible.
- It says nothing about solutions far from the witnesses, about the C1 shell, or about the C2 comparisons.

The earlier numerical Gram computation at the non-stabilizer control zero `zero_E+0134+0136_0124_0_claudeopus55_r1.npy` (`rigidity_zero_E+0134+0136_0124_0_claudeopus55_r2.out`) agrees. It shows 15 eigenvalues of size $\le2\times10^{-13}$ and then a gap to $3.0$. That is **numerical** rigidity at a non-stabilizer zero. The parallel numerical run at the $0127$ witness (`rigidity_0127_claudeopus55_r2.out`) was interrupted and is superseded by Theorem R.

---

## 3. Which orbits carry the rigidity (computer-assisted exact)

Lemma 3 reduces local rigidity of a subfamily of orbits to a covering condition: the union of the orbits' hit sets must be all 8177 non-gauge classes. Since there are at most $2^{11}$ subsets, the script lists all inclusion-minimal rigid subsets (`.out`, lines "inclusion-minimal").

- **Minimal size.** At every witness some **four** mixed orbits (plus $0246$) are already locally rigid. Examples: $0134{+}0135{+}0136{+}0236$ at the $0127$ witness, and $0124{+}0126{+}0134{+}0145$ at the $0235$ witness. The number of minimal sets is 65, 52, 52, 8, 52, 65, 8, 50 for the singleton witnesses (in the order of $E$), and 24 for each pair witness.
- **Per-orbit hit counts** at the $0127$ witness:

  | orbit | 0123 | 0124 | 0126 | 0134 | 0135 | 0136 | 0145 | 0147 | 0235 | 0236 | 0367 |
  |---|---|---|---|---|---|---|---|---|---|---|---|
  | hit classes | 7334 | 7446 | 7446 | 5856 | 7280 | 6096 | 6096 | 7334 | 3584 | 7216 | 5856 |

  Only $0135$ and $0236$ have private classes (3 each).
- **$I_0$ and $I_1$ minus the failing orbit.** At the singleton witness of $c\in E$, the nine-orbit part $I_0\setminus\{c\}$ is rigid, and so is $I_1\setminus\{c\}$, for the six choices $c\in\{0123,0124,0126,0135,0147,0236\}$. The exceptions are the side-exchanging orbits:

  | witness | $I_0\setminus\{c\}$ unhit | $I_1\setminus\{c\}$ unhit |
  |---|---|---|
  | $c=0127$ | 18 (3 extra) | 17 (2 extra) |
  | $c=0235$ | 17 (2 extra) | 18 (3 extra) |

  The pattern is consistent with the shift $S$ of C2, which exchanges $I_0$ and $I_1$.
- **Pair witnesses.** Each pair witness is rigid for both nine-orbit parts it satisfies.

So, near all known points, the $I_0$ problem is overdetermined by at least a whole orbit, and in most places by several. This is *local* evidence that $I_0$ has no solutions. It is not a proof: rigidity says nothing about solution components away from the witnesses.

---

## 4. The extra directions at the $0127$ and $0235$ witnesses

**Proved (single-Pauli classes).** Let a class consist of a single Hermitian Pauli $P$ commuting with $T'_A$, and set $\psi(t)=e^{itP}\varphi=\cos t\,\varphi+i\sin t\,P\varphi$, which lies in $\mathcal S$. For any side $S$ of a cut on which $\varphi$ is flat,
$$
\rho_S(\psi(t))=\cos^2t\,\rho_S(\varphi)+\sin^2t\,\rho_S(P\varphi)
+ i\sin t\cos t\ \operatorname{tr}_{S^c}[P,\varphi\varphi^\dagger].
$$
The first two terms are $I/256$, because $P$ is local and preserves cut spectra. The cross term pairs with a Pauli $\hat Q$ on $S$ as $\langle[\hat Q,P]\rangle$ up to sign. It therefore vanishes iff $P$'s class is not hit by $S$ (Lemma 3). **Hence the whole circle $\psi(t)$ stays exactly flat on every cut not hitting $P$.**

At the $0127$ witness the three extra classes for $I_0\setminus\{0127\}$ are listed in `explore_extra_claudeopus55_r2.out`. One is the single Pauli $X$ on the four high qubits of $A$ (graph frame). Combined with the exact hit data, this proves the following.

> At the $0127$ witness, the solution set of $I_0\setminus\{0127\}$ (and of every satisfied orbit except $0136,0145$) contains the circle $e^{itX_{\rm high}^{\otimes4}}\varphi$, $t\in[0,\pi)$.

**Numerical (`explore_extra_claudeopus55_r2.py`, `explore_second_order_claudeopus55_r2.py`, outputs `.out`).**

- **Along the circle.** $e^2_{0127}=15.000$ at every sampled $t$. At $t=\pi/4$, $e^2_{0136}=e^2_{0145}=1$, while all other orbits stay flat. So the exactly integrable direction does not reduce the $0127$ defect.
- **The other two 0127 directions** (four-term classes) leave the solution set at second order. For a fixed $t$, $e^2$ of the satisfied orbits grows like $t^4$.
- **Sampling the 3-sphere of directions** at $t=0.03$, the ratio $\sum e^2/t^4$ has minimum about $0.05$, reached near the integrable direction (sampling resolution).
- **At the $0235$ witness** the two extra classes commute. The ratio stays between $63.7$ and $95.3$ on the whole circle of directions. Numerically, then, $\psi_{0235}$ is a second-order isolated point of $I_0\setminus\{0235\}$, so this witness offers no path either.

An exact second-order certificate (Lyapunov–Schmidt: the projected Hessian has no real zero on the 2-dimensional extra space) would upgrade that last statement to "proved". I did not carry it out.

---

## 5. Consequences and the exact remaining system

**A trivial global margin around the witnesses (proved).**

- For unit vectors, $\|\rho_S(\psi)-\rho_S(\varphi)\|_F\le\|\psi\psi^\dagger-\varphi\varphi^\dagger\|_1\le2\|\psi-\varphi\|$. Hence $|e_C(\psi)-e_C(\varphi)|\le32\|\psi-\varphi\|$.
- The cut defects are gauge invariant.
- Consequently, any common zero of a system containing an orbit the witness fails satisfies $\min_{g\in\mathcal G}\|\psi-g\psi_w\|\ge\sqrt3/32$. This becomes $\sqrt{15}/32$ for the $0127$ and $0235$ singleton witnesses.

Together with Corollary R this says how far a solution must be from what is known. It is not a covering argument.

**Why this does not close C3, and what it suggests.**

1. The local picture is now exact: all twelve known zeros are rigid, mostly with large redundancy (four orbits suffice). A global exclusion still needs a certificate that sees solutions far from these points. Round 1 showed that degree-two (one-copy) certificates in the $U$ presentation are impossible. Together with the exact feasible Pauli LP (`pauli_lp_gpt62astra_r1.out`), this rules out the cheap linear and one-copy certificates.
2. Lemma 3's covering structure holds only at stabilizer points. At a generic point the Jacobian rows are dense. Any second-order or interval argument would have to work in the full 8177-dimensional chart, which I could not make tractable.
3. The companion round-2 attempt (`proof_gpt62astra_r2.md`) is complementary and does not overlap with this file. It excludes the minimum-support (512-word) branch and gives the block-trace bound $\sum_j|\operatorname{tr}V_j|^2\le256$ forced by $0127$ and $0235$.

**Exact remaining system (unchanged).** On $3840/17\le\operatorname{tr}H^2\le65280$, decide the existence of a real common solution of:

- $q_w(V)=0$ for all 299,140 retained labels $w\in W$;
- the 16,384 real equations $V(I-iH)=I+iH$;
- the 8,177-variable rational Hermitian gauge of C1;
- optionally, the C2 comparisons $b_g(V)\ge0$ for $g\in G$.

A certificate for any subset suffices. By §§2–4, any infeasible subsystem of whole orbits must still contain all of $E$ and two opposite side-exchanging orbits ($I_0$ or $I_1$) (round 1, §3, with the scope of §1 item 3). Moreover, near every known partial solution such a subsystem is locally rigid and therefore excluded only locally. Corollary R and the margin above do not exclude anything globally.

---

## Files (this folder) and replay

| script | output | content | label |
|---|---|---|---|
| `rigidity_exact_claudeopus55_r2.py` | `rigidity_exact_claudeopus55_r2.out` | §§2–3: twist search, commutant basis, closed-form Jacobian with dense cross-check, hit classes, gauge kernel, minimal rigid subsets, $I_0/I_1$ parts | computer-assisted exact |
| `explore_extra_claudeopus55_r2.py` | `explore_extra_claudeopus55_r2.out` | §4: extra classes at the $0127$/$0235$ witnesses; single-direction families | class lists exact; cut errors numerical |
| `explore_second_order_claudeopus55_r2.py` | `explore_second_order_claudeopus55_r2.out` | §4: second-order ratios over directions | numerical |
| `orbits_claudeopus55_r2.py` | `orbits_claudeopus55_r2.out` | §1 item 2: exhaustive $T^2$ check; orbit classification; twisted-transpose data for $0127,0235$ | computer-assisted exact |
| `rigidity_claudeopus55_r2.py` | `rigidity_zero_E+0134+0136_0124_0_claudeopus55_r2.out`, `rigidity_0127_claudeopus55_r2.out` (interrupted) | numerical Gram spectra (§2 scope remark) | numerical |

```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\rigidity_exact_claudeopus55_r2.py            # all twelve witnesses, ~1 min
& $py -B .\explore_extra_claudeopus55_r2.py 0127 I0
& $py -B .\explore_extra_claudeopus55_r2.py 0235 I0
& $py -B .\explore_second_order_claudeopus55_r2.py 0127 I0
& $py -B .\explore_second_order_claudeopus55_r2.py 0235 I0
```

Dependencies are NumPy and SciPy (sparse is not needed; `expm` is used only in the numerical explorations) and the archived `transport_verify_r1.py` of `../../twisted-44-nogo-96644ba6/L3/`. The exact script uses no floating point in any asserted quantity.

**References.**

- G. Stengle, "A Nullstellensatz and a Positivstellensatz in semialgebraic geometry", *Math. Ann.* **207** (1974) 87–97. This is the certificate format of `../plan.md`; no certificate is claimed here.
- D. Gottesman, *Stabilizer codes and quantum error correction*, PhD thesis, Caltech (1997), arXiv:quant-ph/9705052, Ch. 3. This is the Pauli/stabilizer expectation calculus behind Lemma 2.
- M. Hein, J. Eisert, H. J. Briegel, "Multiparty entanglement in graph states", *Phys. Rev. A* **69** (2004) 062311. This gives the graph-state stabilizers and the criterion "maximally mixed on $S$ iff no stabilizer element is supported on $S$", used in Lemma 3 and asserted in the script via the bijectivity tables.

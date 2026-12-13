# L3, round 1: a transport-rank obstruction and a ten-orbit barrier

**Status: L3 remains open. No AME counterexample.** Two partial results:

1. **Proved, using a published computer-assisted classification.** If the common unitary maps a binary projective Pauli subgroup of rank at least 14 to Paulis by conjugation, then its normalized Choi tensor has $\max_C e_C\ge 1/3$. Thus a solution needs Pauli transport rank at most 13, not just a non-Clifford unitary. This restriction holds in all eight characters, but does **not** exclude any whole eigenspace.
2. **Computer-assisted exact.** In the actual $-i$ character, *every selection of at most nine of the twelve mixed cut orbits* is simultaneously feasible with a **single** block unitary. In particular even all the $2{:}2$ mixed cuts together with the flat cycle cut are feasible. There are only two ten-orbit selections not ruled out as potential obstruction sets by the witnesses below. Some witnesses are flat on 34 of the 35 cuts. The same barriers hold for $1,-1,i$. They are not counterexamples to L3.

## 1. A nonlinear obstruction for high Pauli transport rank

Use the two-qubit model of each ququart. Work with Hermitian Pauli representatives, ignoring signs when speaking about their binary labels. For a $256\times256$ unitary $U$ define

$$
\mathcal P_U=\{[Q] : U Q U^\dagger \text{ is a signed Pauli}\}
       \ \subseteq\ \mathbb F_2^{16}.
$$

This is a vector subspace by multiplicativity (products can be rephased to Hermitian representatives). For the cycle-flat Choi tensor with flattening $U/16$, any independent family in $\mathcal P_U$ gives equally many independent signed Pauli stabilizers on the 16 physical qubits. Indeed, $(UQ U^\dagger)\otimes Q^{\mathsf T}$ fixes the vector by the flattening rule and $Q^2=I$. These operators commute, since the two factors have identical Pauli commutation signs, and independence follows by projection to the second factor.

**Theorem (proved, with cited classification).** For any pure eight-ququart state fixed by at least 14 independent signed binary Paulis, $\max_C e_C\ge 1/3$. In particular the assertion applies to every block unitary with $\dim_{\mathbb F_2}\mathcal P_U\ge14$.

Here is the pure-state ingredient, stated separately because it gives a quantitative result and uses no coding classification.

**Two-logical-qubit lemma (proved).** Every pure two-qubit state has a maximal commuting Pauli subgroup whose three nonidentity Pauli expectations all have modulus at least $1/3$. The constant in this lemma is optimal.

*Proof.* Write $a_i=\langle\sigma_i\otimes I\rangle$, $b_j=\langle I\otimes\sigma_j\rangle$, $C_{ij}=\langle\sigma_i\otimes\sigma_j\rangle$ for $i,j\in\{1,2,3\}$. Define the real skew matrix

$$
J=\begin{pmatrix}[a]_\times&C\\-C^{\mathsf T}&[b]_\times\end{pmatrix},
\qquad [a]_\times x=a\times x .
$$

It is orthogonal. In Schmidt form $\cos\theta\,|00\rangle+\sin\theta\,|11\rangle$ one has $a=b=(0,0,\cos 2\theta)$ and $C=\operatorname{diag}(\sin 2\theta,-\sin 2\theta,1)$, giving $J^2=-I$ by multiplication. Local unitaries rotate the two Pauli triples by proper orthogonal matrices $R,S$; their action conjugates $J$ by $\operatorname{diag}(R,S)$, since $[Ra]_\times=R[a]_\times R^{\mathsf T}$. This proves the assertion for every pure state by Schmidt decomposition.

Put an edge between $i,j$ of six vertices when $|J_{ij}|\ge1/3$. We show this graph has a perfect matching. By Tutte's 1-factor theorem [T], a failure gives a set $S$ such that the number of odd components outside $S$ is greater than $|S|$. Their parities agree, so the excess is at least two; consequently $|S|\le2$.

- If $|S|=0$ and there is a singleton, its row has squared norm $<5/9$. If there is no singleton there must be exactly two components of size three. On one of these, the $3\times3$ principal skew block has a unit null vector. Extending it by zero, $J$ maps it into the other three coordinates with norm $<1$, since the $3\times3$ cross block has Frobenius norm $<1$. Both contradict orthogonality.
- If $|S|=1$, at least two of the five remaining vertices are singleton components. Their rows have combined squared norm 2. At most 1 is in the column of $S$, and less than $8/9$ is in the remaining columns (the two diagonal entries vanish). This is impossible.
- If $|S|=2$, all four remaining vertices are singleton components. Their rows have combined squared norm 4, of which at most 2 lies in the two columns of $S$ and less than $12/9$ in the remaining columns. Again impossible.

A matching consists either of three cross edges, giving $\sigma_i\otimes\sigma_{\tau(i)}$ for a permutation $\tau$, or of one cross edge and two internal edges, giving $\sigma_i\otimes\sigma_j,\sigma_i\otimes I,I\otimes\sigma_j$. In both cases the three labels commute and the product of two is the third up to sign. This proves the lemma. For optimality, take a product of two qubits each with Bloch vector $(1,1,1)/\sqrt3$. All two-body Pauli expectations have modulus $1/3$, and every maximal commuting subgroup contains a two-body Pauli (a commuting pair of one-body generators must use distinct qubits). $\square$

*Proof of theorem.* Choose 14 stabilizers and let $S$ be the signed group they generate; it has no $-I$. Its joint $+1$ eigenspace has dimension $2^{16-14}=4$: the group average is a projector whose trace is this number, since all nonidentity terms are traceless. This space is two logical qubits with logical Pauli labels $S^\perp/S$ (taking binary labels in this quotient). Indeed, this quotient is a four-dimensional nondegenerate symplectic space. Lift a symplectic basis: its two commuting $Z$ representatives have four joint eigenspaces on the code interchanged by the two $X$ representatives, hence all are one-dimensional. Choosing their phases by the commuting $X$ translations realizes the usual two-qubit Pauli representation on the code.

Apply the lemma to the given pure logical state. The inverse image of the resulting maximal isotropic plane in $S^\perp$ is a maximal isotropic physical space $L$ of dimension 16. Choosing commuting Hermitian representatives for its generators, with signs extending $S$, gives a physical stabilizer state (not necessarily the state being bounded). By Ball–Moreno–Simoens [BMS], some **nonidentity** label in $L$ has ququart site weight at most four. Otherwise that stabilizer state would be an additive $\mathbb F_4$ stabilizer AME$(8,4)$; the site-local binary/ququart Pauli identification is part of the cited result. On our original vector, the corresponding Pauli has expectation of modulus 1 if in $S$, and at least $1/3$ otherwise: in the latter case its restriction to the code is, up to sign, one of the three selected logical Paulis. Enlarge its support to four sites $C$. Pauli orthogonality gives $e_C^2=\sum_{P\ne I,\ \operatorname{supp}P\subset C}|\langle P\rangle|^2$, proving the theorem. $\square$

**Limitation (proved).** In fact a dense open subset of the block-unitary slice has Pauli transport rank **one**. From $RU=\mu UR$ we get $U^\dagger R^4 U=\mu^4 R^4$, so $R^4=D^{\otimes4}$ always works. For the reverse generic statement, write $U=U_0 H$, fixing one block unitary $U_0$ and varying $H$ over the full unitary centralizer of $R$, a connected product of $U(32)$'s. For fixed Pauli representatives $P,Q$ and a fixed sign, $U Q U^\dagger=\pm P$ is a closed real-analytic equation on this connected manifold. If it holds on any nonempty open set then it holds identically, by the real-analytic identity theorem. Evaluating at $H=I$ then shows $Q$ commutes with every $H$. In particular $Q$ commutes with $R$ itself: cyclically permuting its four Pauli labels and applying the onsite $D$ (which changes only a sign) leaves all labels fixed. Hence $Q$ is $Q_0^{\otimes4}$ up to sign. It also commutes with $K^{\otimes4}$ for every $K\in U(2)\times U(2)$ block diagonal in the $D$ grading. Thus $KQ_0K^\dagger$ is proportional to $Q_0$ (equality of nonzero simple tensor powers); the phase is 1 by Hermiticity and connectedness. The commutant of these $K$ consists of independent scalars on the two $D$ blocks, so a Hermitian unitary in it is $\pm I$ or $\pm D$. Apart from the identity and $D^{\otimes4}$, then, every Pauli transport condition is closed with empty interior. There are finitely many such conditions, proving the claim.

The three-logical-qubit parent code of the previously known $\psi_*$ has 13 specified physical checks, not 14. We did not assume every tensor is encoded in it, or use its lower bound for the full sector.

## 2. Exact compatibility tests with a single multiplicative transport

Write $\mathcal C$ for the twelve mixed orbit representatives of L2. Each row below specifies one graph; for **each** character $\mu=-i$ and $\mu=1$, that graph gives a normalized tensor, with character-dependent local basis and graph phase, whose only nonflat orbits are in the first column. In all cases the cycle cut $0246$ is flat. Thus by L2 the witness supplies **one common unitary** satisfying *all Pauli trace equations in all the other orbits*, not an operator-space isometry, ensemble or separate choice for each cut.

| Exactly the nonflat orbit representatives | Graph code |
|---|---|
| 0123 | `000100010100110110010011011001` |
| 0124 | `101001011001110011001000101010` |
| 0126 | `101001011011000110101000101001` |
| 0127 | `000001100001010001110101101101` |
| 0135 | `010100110111101000110010111000` |
| 0147 | `101111011000000101101110011001` |
| 0235 | `011001001101000000101100000110` |
| 0236 | `101001011100110100000000111001` |
| 0134, 0145 | `01011022` |
| 0145, 0367 | `01010221` |
| 0134, 0136 | `01011220` |
| 0136, 0367 | `01010122` |

**Construction and verification (computer-assisted exact).** Here are the graph convention and a proof that the integer checks suffice. Order the sites $(0,4,2,6,1,3,7,5)$, with two bit positions per site; rotate each length-four list forward. A graph is a binary symmetric zero-diagonal $16\times16$ matrix $A$. Each of the two cycles has one $2\times2$ adjacency block from any site to its successor, transposed on the reverse edge, and one symmetric opposite-site block. The 30-bit encoding gives four row-major entries and three upper-triangle entries for these two blocks on the first cycle, the same seven on the second, then four cross-cycle blocks indexed by displacement (second position minus first, modulo four), row-major in each. Same-site blocks are zero. The eight-digit codes instead specify $\mathbb F_4$ edges: nearest and opposite scalar on each cycle, then the four cross-cycle scalars. Use binary basis $1,\omega$ with $\omega^2=\omega+1$, encoded as 1,2. A scalar edge $w$ has binary block $(\operatorname{Tr}_{4/2}(w\omega^{p+q}))_{p,q=0,1}$.

For $x\in\mathbb F_2^{16}$ set $q(x)=\sum_{k<l} A_{kl}x_kx_l$ and use the graph-basis state

$$
|G_v\rangle=2^{-8}\sum_x (-1)^{q(x)+v\cdot x}|x\rangle.
$$

Let $g,h$ be binary masks supported on the two initial sites, with pieces $g_A,g_B,h_A,h_B$ (subscripts here designate the initial site of each cycle, not whole-half Paulis). Both $g_A,g_B$ are nonzero. Use initial-site twists $P(g_s,h_s)=i^{g_s\cdot h_s} X^{g_s}Z^{h_s}$ with the exponent the binary dot product in $\{0,1\}$, and optionally negate the first twist. These Hermitian Paulis are traceless involutions and hence unitarily conjugate to the specified $D$ with eigenvalue multiplicities $(2,2)$. Choose $K_sP_sK_s^\dagger=D$ for the actual signed twists $P_s$, and use $K_A$ at all four sites of the first cycle and $K_B$ at all four sites of the second. This product commutes with the site permutation, so it takes the signed-Pauli twisted eigenstate to a state of the *exact physical $T$*, preserving every cut spectrum.

The verifier prints $g_A,g_B,h_A,h_B,v$ and the optional sign exponent for both characters in every row. It checks all 65,536 computational words: under permutation and the twists $x$ goes to $y=\pi x+g$ with phase

$$
i^{(g_A\cdot h_A)+(g_B\cdot h_B)+\mathrm{adjust}}(-1)^{h\cdot\pi x}.
$$

Multiplying this by the graph coefficient at $x$ must give $\mu$ times the coefficient at $y$. This is checked as an integer congruence modulo four, including the sign at the correct site after permutation.

For any balanced cut, if $r$ is the binary rank of the $8\times8$ graph cross block, the cut has $2^r$ nonzero Schmidt coefficients, all equal to $2^{-r/2}$. Indeed the within-side quadratic and linear terms are local diagonal unitaries across this split. The remaining matrix is $2^{-8}(-1)^{x_C^{\mathsf T} A_{C,\bar C}x_{\bar C}}$: its rows are proportional to orthogonal binary characters, with each of $2^r$ characters occurring $2^{8-r}$ times. Thus $e_C^2=2^{8-r}-1$ exactly. The verifier performs binary elimination for every one of the 35 cuts. In rows `0127` and `0235`, exactly one cut has rank $r=4$ and the other 34 have $r=8$; all listed failures in the other rows have $r=6$, not 8. This independently certifies that none of the rows is an AME solution.

**Ten-orbit consequence (proved from the exact witnesses).** Any infeasible subsystem must use at least one test from each of

$$
E=\{0123,0124,0126,0127,0135,0147,0235,0236\}.
$$

Otherwise the corresponding singleton-failure witness satisfies the entire subsystem. Of the remaining four orbits the subsystem must also contain *both* members of $\{0134,0367\}$ or *both* members of $\{0136,0145\}$: the last four failure pairs are the edges of the complete bipartite graph between these pairs, and the selected orbits must hit every edge. Thus $E$ plus one of these two pairs are the only minimal candidates allowed by the table; their infeasibility is **not** asserted. In particular, omitting orbit `0124` yields a common unitary that works for every $2{:}2$ mixed cut, including both side-exchanging fixed cuts, and the cycle cut. The table extends to $i,-1$ by the character equivalences of L1, not to the primitive eighth-root class.

**What remains.** A proof of L3 must still control the low-transport-rank block unitaries on at least the indicated set of mixed orbit tests. The one-copy rank-four affine witness in `../plan.md` does not prove a unitary exists there. Conversely, neither the quantitative high-transport-rank exclusion nor the absence of an AME in these graph ansätze proves a positive gap on the full slice. No conclusion on the sharp bound.

## Replay and references

From this `L3` directory (no background processes):

```powershell
$py='C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\transport_verify_r1.py | Tee-Object -FilePath .\transport_verify_r1.out
```

The verifier is independent of discovery and uses only the standard library. The NumPy scripts `transport_graphs_r1.py` (finite $\mathbb F_4$ family) and `transport_binary_r1.py` (seeded sampling of binary graphs) have their corresponding `.out` files alongside them. The sampling uses integer bit operations; only the positively verified witnesses, not a negative search result, enter the barrier. No numerical optimization is used.

- [T] W. T. Tutte, “The Factorization of Linear Graphs,” *J. London Math. Soc.* **s1-22** (1947), no. 2, 107–111, doi:10.1112/jlms/s1-22.2.107 (1-factor theorem).
- [BMS] S. Ball, E. Moreno and R. Simoens, *Stabiliser codes over fields of even order*, arXiv:2401.06618v2, Definitions 3, 7 and 18, Corollaries 23–24 (binary/ququart identification), §5.2 and Lemma 49 (nonexistence of the pure additive $[[8,0,5]]_4$ code via the $[[7,1,4]]_4$ classification). The classification is cited, not recomputed here.
- Local context: `notes/aletheia/36426e0b-0034-4477-afa5-8711502fdc9b/{draft_1.md,review_1.md}`, especially the line endpoints, restricted code bound and fixed-average barrier; `notes/aletheia/necessary-conditions/draft_2.md`, Theorem 1 and Proposition 3.3, which concern different plain-permutation tests. None of these is used to infer infeasibility of a full twisted sector.

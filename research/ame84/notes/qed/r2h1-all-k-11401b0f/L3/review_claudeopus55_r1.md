# Independent review of `proof_claudeopus55_r1.md`

**Verdict: gap.** The submission correctly identifies the full-support problem and establishes several barriers to proving nonexistence. It neither rules out a simultaneous solution of the 35 histogram tests nor gives one. In particular, its graph passes 34 cuts, not 35. I replayed every directly cited script and independently certified the LP claim with shadows over the rationals. A feasible point of that relaxation is not a phase labelling.

## Statement, equivalence and gauge — proved

I fetched the [H1 API step](https://lefttosolve.com/api/problems/OpenQuantumProblem35.ame_8_4_open) and checked that its statement occurs verbatim in the [published Lean reduction](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean). At $k=256$, cardinality forces $C=Q^8$, balance is automatic, and every row pair has 256 common columns. The L2 test in `../plan.md` uses one common assignment $z_x\bmod M$, $M=2^{65512}$. There is no minimum-distance, period, stabilizer, or sign assumption in L3. The known exclusions for small $k$ impose no such extra restriction here.

For the state with coefficients $2^{-8}\zeta^{z_x}$, the norm is one. On an oriented cut the diagonal of the row marginal is $2^{-16}256=1/256$ and the off-diagonal is $2^{-16}\sum_t h(t)\zeta^t$. Because $X^{M/2}+1$ is the minimal polynomial, the sum is zero iff all coefficients of its reduced polynomial of degree less than $M/2$ vanish, exactly the antipodal histogram condition. One row order suffices by conjugation; one orientation suffices because the square coefficient matrix has scalar row Gram matrix iff it has scalar column Gram matrix. This proves precisely the equivalence in Proposition 1.2, including the converse up to global phase. It does not show that an arbitrary AME state can be taken flat and dyadic. A full pass would refute L3, give the full-support H1 witness by L2, and yield an AME state directly.

One-site additions shift each row-pair histogram by a constant and do not change the test. With the convention $u_i(0)=0$, fixing the origin and its 24 distance-one words determines each of the 25 gauge parameters uniquely; this does not remove other symmetries. Odd multiplication preserves the antipode, and coordinate or alphabet permutations only relabel cuts, rows and columns. The observation that a proper subset of cuts is satisfiable is not, on its own, a proof that no particular additional label is forced by those constraints. Also, the statement is a *restricted* nonexistence question relative to unrestricted AME nonexistence; no strict logical separation of the two existential decisions is demonstrated.

## Proper subfamilies of cuts — computer-assisted exact

`graph34.py` reproduced the printed matrix from seed 0. Its integer Gram tests pass on 34 cuts and their reverses, failing only on $\{0,1,3,5\}\mid\{2,4,6,7\}$. The recorded transport to a cut with row set $\{0,1,2,3\}$ also reproduced. All Gram entries have absolute value at most 256, so integer overflow is not an issue.

I independently checked the printed matrix without the search, label generator, or Gaussian elimination. The trace pairing on $\mathbb F_4$ is nondegenerate: for $u\ne0$, choose $v=u^{-1}\omega$ with $\operatorname{Tr}(\omega)=1$. On a cut the within-side quadratic terms factor out as diagonal signs, leaving row differences that are characters $b\mapsto(-1)^{\operatorname{Tr}((a-a')^{\mathsf T}\Gamma_{ST}b)}$. A nontrivial character sums to zero by translation by an element of sign $-1$; a trivial one sums to 256. Thus invertibility of $\Gamma_{ST}$ is necessary and sufficient. The independent Leibniz determinant check finds exactly the two failed orientations among 70. Interpreting the signs as $0,M/2$ gives the same histogram test in the actual modulus, not just at modulus two. Transitivity on cuts moves the failure to any omitted cut. This proves that **no proper subset of the unstrengthened cut tests alone implies nonexistence**. Corollary 3.2 should say “proof of L3,” not “refutation of L3,” at its first occurrence.

## LP claims — proved reduction, computer-assisted exact feasibility

The purity expansion uses Hermitian Paulis with $\operatorname{Tr}(EF)=2^{16}\delta_{E,F}$. The shadow identity follows by conjugating the transpose by $Y^{\otimes16}$; this multiplies each Pauli coefficient by its qubit-weight sign. Both trace identities have the stated normalization, and the shadow trace is nonnegative because its two factors are positive semidefinite. The bounds and the low-site-weight and diagonal zeroes are necessary. Although the scripts do not impose the fixed-translation Parseval equations explicitly, they follow from purity on the diagonal Paulis: writing $A_{\alpha,\beta}=|\langle X^\alpha Z^\beta\rangle|^2$, the diagonal purity rows say

$$
\delta_{\gamma,0}=2^{-16}\sum_{\alpha}(-1)^{\gamma\cdot\alpha}\sum_\beta A_{\alpha,\beta}.
$$

Fourier inversion yields $\sum_\beta A_{\alpha,\beta}=1$ for every $\alpha$. The sum over each specified nonzero site pattern of $\alpha$ is therefore $3^{|T|}$.

The six-class symmetrization is lossless for the stated constraints: site permutations, within-site swaps, and the single-qubit phase-gate permutation preserve the commutation characters, qubit weight, and the other restrictions. For the coarser symmetry, the shear matrices alone leave the lower coordinate $u$ fixed and are not transitive on the entire complement of the diagonal Lagrangian. For any fixed nonzero $u\in\mathbb F_2^2$, $B\mapsto Bu$ from symmetric matrices is surjective (check $u=(1,0),(0,1),(1,1)$). The stabilizer also contains $\operatorname{diag}(A,A^{-\mathsf T})$, with $A\in\operatorname{GL}(2,2)$, which moves between nonzero lower coordinates. This repairs the orbit argument and leaves the stated coarse transform unchanged.

`lp3.py 8 4 1` reproduced the printed rational point exactly. The independent checker enumerates the sixteen site Paulis to reconstruct the coarse transform and verifies the printed point without invoking HiGHS. All three `lp_flat.py` runs reproduced the recorded numerical results; at `(8,4,1)` the equality residual is about $2.12\times10^{-14}$ and the smallest shadow value about $-4.29\times10^{-15}$. Those floating-point runs alone do not prove exact feasibility.

**Additional exact certificate.** The printed three-class point itself lifts to a six-class point satisfying all the stated shadows. Give each Pauli in a coarse composition $(i,j,k)$ the common value $A_{i,j,k}$ divided by the size of that coarse class. To compute the six-class enumerator of the lift, replace each of the three variables of the printed polynomial by the average of the corresponding six-class variable over the site Paulis in that coarse class. For its ordinary or signed transform, replace that variable instead by the average, over site input Paulis $F$ of that class, of

$$
\sum_E \chi(E,F)s_{\mathrm{class}(E)}
\quad\text{or}\quad
(-1)^{\mathrm{wt}(F)}\sum_E\chi(E,F)s_{\mathrm{class}(E)},
$$

respectively, where $E$ runs over the sixteen site Paulis and the weight counts qubits of the site. These substitutions give the actual eight-site class sums because for a given coarse composition site-type placements contribute the same polynomial and character factors multiply across sites. The lift and both transforms are constant within each six-class orbit, so checking the class sums checks the per-Pauli constraints. `verify_claudeopus55_r1.py` verifies exact purity of the lift and nonnegativity of the entire signed polynomial (671 nonzero coefficients; the smallest positive coefficient before division by $4^8$ is $8192/2187$). Bounds and prescribed zeroes carry over from the coarse point. Thus the specified LP, including shadows, is feasible in exact arithmetic. This does not exclude other linear refinements beyond those stated and gives no conclusion about realizability by dyadic amplitudes.

## Restricted label families — proved implications using cited results

- The quadratic bit phase is a binary graph-state phase with single-qubit phase gates applied. If 4-uniform on the paired sites, the stabilizer has no nonidentity element of site weight at most four, since such an element would have expectation of modulus one rather than zero. The grouped code has distance at least five; a distance greater than five would force all five-site marginals maximally mixed, impossible by their Schmidt ranks across $5\mid3$. Ball, Moreno and Simoens, [*Stabiliser codes over fields of even order*, arXiv:2401.06618v2](https://arxiv.org/html/2401.06618v2), §3.1/Corollaries 23–24 and §5.2/Lemma 49, cover the grouped additive stabilizer and exclude $[[8,0,5]]_4$. This is a literature-based exclusion, not an independent replay of their classification.
- For the displayed ring-quadratic phase, the state is precisely a canonical $\mathbb Z_4$ graph state. Wójcik, Makuta, Bruzda and Augusiak, [*On Non-Existence of Absolutely Maximally Entangled Canonical Graph States in Even Local Dimensions*, arXiv:2603.18193v3](https://arxiv.org/html/2603.18193v3), §III Theorem 1, applies since $8$ is divisible by four and $4$ is even. This does not identify the canonical ring graphs with all finite-field stabilizers or with all dyadic labels.
- For the real-sign variant mentioned as future work, an odd number of $Y$ factors does make the corresponding Pauli skew under transpose and its expectation zero on a real vector. These extra constraints were not included in the certified LP.

## Saved replay records

| Commands | Output |
|---|---|
| `graph34.py` | `verify_claudeopus55_r1_graph34.txt` |
| `lp3.py 8 4 1` | `verify_claudeopus55_r1_lp3.txt` |
| `lp_flat.py 6 3 1 highs-ipm`, `lp_flat.py 8 4 0 highs-ipm`, `lp_flat.py 8 4 1 highs-ipm` | `verify_claudeopus55_r1_lp_flat.txt` |
| `verify_claudeopus55_r1.py` (independent exact checks) | `verify_claudeopus55_r1_output.txt` |

The exact remaining obligation is to exclude every $z:Q^8\to\mathbb Z/M$ on the simultaneous 35 tests, or exhibit a labelling passing them all. Neither was done.

# L4 — the sector-supported three-copy lift, characters $(-i,-i,+i)$ (claudeopus55, round 1)

**Result.** No separator was found, so C3 is **not** proved. This is not a counterexample to anything: L4 is a test. Two exact negative results fix the scope tested.

1. **Witness barrier (Theorem 2; proved, with computer-assisted exact input).** Consider the *complete* sector lift: any number of replicas, all ordinary and one-copy-transposed PSD rows, sector support, every polynomial identity valid on $V$ (S1 rotation, S2, twist and Pauli decorations), and Pandya's rows. Suppose its degree-lift flatness rows are used only on a set $\mathcal C$ of cuts. If $\mathcal C$ contains neither of the two ten-orbit sets
   $$I_0=E\cup\{0134,0367\},\qquad I_1=E\cup\{0136,0145\},\qquad E=\{0123,0124,0126,0127,0135,0147,0235,0236\},$$
   then the lift has an exact feasible point. Hence it has no Farkas separator. In particular, any separator must use flatness on all eight orbits in $E$.
2. **Two-replica mixed family (Proposition 4; computer-assisted exact).** The rows of the mixed family that act trivially on one $\psi$ replica form an all-orbit, sector-sensitive LP. It includes $|\psi^{\mathsf T}\psi|^2=0$, a constraint that is not vacuous. This LP has an exact rational feasible point.

Everything else is labelled. No numerical solver output is used as evidence.

Files (all in this folder): [`witness_barrier_claudeopus55_r1.py`](witness_barrier_claudeopus55_r1.py) / [`.out`](witness_barrier_claudeopus55_r1.out), [`two_replica_mixed_claudeopus55_r1.py`](two_replica_mixed_claudeopus55_r1.py) / [`.out`](two_replica_mixed_claudeopus55_r1.out).

## 0. Setting and conventions

The conventions follow [plan.md](../plan.md), L2–L4, and the [C3 plan](../../c3-structural-8e60bbc6/plan.md):

- Sites are $0,\dots,7$. $\pi=(0\,4\,2\,6)(1\,3\,7\,5)$, $D=\operatorname{diag}(1,1,-1,-1)$, and $T=D_0D_1P_\pi$. Here $P_\pi$ moves the content of site $s$ to site $\pi(s)$, and the gates act at the destinations. $T$ is a signed permutation matrix, hence real orthogonal; $T^4=D^{\otimes 8}$ and $T^8=I$. These facts are rechecked exactly in the barrier script.
- $V=\ker(T+iI)$ and $\Pi=\tfrac18\sum_r i^rT^r$.
- A *cut* is a 4-set up to complement. There are 35 cuts, falling into 13 orbits under $\pi$; a cut is named by its representative containing 0, and an orbit by its least such name.

**The lift.** It is the plan's L4 object: a linear functional $\ell$ standing for $Q\mapsto \operatorname{Tr}(\rho^{\otimes 3}Q)$, with $\rho=|\psi\rangle\langle\psi|$, subject to the following rows.

- Replica symmetry: support on $\operatorname{Sym}^3$.
- Sector support: $\Pi^{\otimes3}\Omega=\Omega=\Omega\Pi^{\otimes3}$.
- Degree-lift flatness: $\operatorname{Tr}_{A^c,r}\Omega=(I_A/4^{|A|})\otimes\operatorname{Tr}_r\Omega$ for $|A|\le4$.
- $\Omega\succeq0$ and $\Omega^\Gamma\succeq0$. Here $\Gamma$ transposes the third replica, so the mixed family is $\operatorname{Tr}((\rho\otimes\rho\otimes\bar\rho)P)\ge0$ for $P\succeq0$, with characters $(-i,-i,+i)$.
- Any finite dictionary of rows built from these: Gram matrices of twisted words and Pauli insertions, the S1/S2 relations, and the undecorated rows of L1–L2.

A **separator** is a finite exact Farkas combination of such rows. It has nonnegative multipliers on positivity rows and free multipliers on equality rows, it cancels every non-constant coordinate, and it leaves a negative constant.

## 1. Pure sector states give exact feasible points (proved)

**Lemma 1.** Let $\phi\in V$ be a unit vector and $\rho_\phi=|\phi\rangle\langle\phi|$. Let $\mathcal A$ be the family of sets $A$ with $|A|\le 4$ such that $(\rho_\phi)_A=I/4^{|A|}$. Then $\Omega_\phi=\rho_\phi^{\otimes 3}$ (and $\rho_\phi^{\otimes k}$ for any $k$) satisfies every row of the lift except possibly the flatness rows for sets $A\notin\mathcal A$:

1. replica symmetry;
2. sector support, ordinary and transposed;
3. ordinary and transposed positivity;
4. every identity valid for all vectors of $V$;
5. the flatness rows for every $A\in\mathcal A$.

*Proof.*

- **(1)** $\phi^{\otimes3}\in\operatorname{Sym}^3$.
- **(2)** $\Pi\phi=\phi$ gives $\Pi^{\otimes3}\Omega_\phi=\Omega_\phi=\Omega_\phi\Pi^{\otimes3}$. Since $T$ is real, $T\bar\phi=\overline{T\phi}=i\bar\phi$. Hence $\bar\Pi\bar\phi=\bar\phi$ and $\Omega_\phi^\Gamma=\rho_\phi\otimes\rho_\phi\otimes\bar\rho_\phi$ is supported on $\Pi\otimes\Pi\otimes\bar\Pi$.
- **(3)** $\Omega_\phi\succeq0$, and $\Omega_\phi^\Gamma=\rho_\phi\otimes\rho_\phi\otimes\rho_\phi^{\mathsf T}\succeq0$ because $\rho^{\mathsf T}_\phi\succeq0$.
- **(4)** The rows are evaluated at an actual vector of $V$.
- **(5)** $\operatorname{Tr}_{A^c,r}\rho_\phi^{\otimes3}=(\rho_\phi)_A\otimes\rho_\phi^{\otimes2}=(I_A/4^{|A|})\otimes\operatorname{Tr}_r\rho_\phi^{\otimes 3}$.

Consequently, a separator evaluated at $\Omega_\phi$ has value at least 0. The positivity rows contribute nonnegative amounts. Every equality row used vanishes, provided its flatness rows involve only sets in $\mathcal A$. The constant equals the value of the whole combination, so it would be $\ge0$, a contradiction. $\square$

The same argument applies verbatim to any number of replicas and to any further valid row family. It also applies to the S1 diagram calculus: sewing a ket–bra pair across a set $A$ is the flatness row for $A^c$.

## 2. The barrier (proved + computer-assisted exact)

**Exact witnesses (computer-assisted exact).** The twelve archived graph records of [`transport_verify_r1.py`](../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py) are decoded as data, using its `matrix`/`graph_phases`/`twist`. Each gives an explicit vector $\varphi$ with entries $\pm1$ in the physical basis, as in [`witnesses_claudeopus55_r1.py`](../../l3-certified-53689d8c/C3/witnesses_claudeopus55_r1.py). The script [`witness_barrier_claudeopus55_r1.py`](witness_barrier_claudeopus55_r1.py) checks the following with integer and Gaussian-integer arithmetic only, using its own implementation of $T$:

1. There are signed Hermitian two-qubit Paulis $P_A,P_B$ with $(P_A)_0(P_B)_1P_\pi\varphi=-i\varphi$ exactly. They satisfy $P_X^2=I$, $\operatorname{tr}P_X=0$ and $P_X^\dagger=P_X$.
2. For every set $A$ with $|A|\le3$: $M_AM_A^{\mathsf T}=4^{8-|A|}I$, where $M_A$ is the integer flattening with rows $A$. Hence $\varphi$ is flat on $A$.
3. The 4-sets on which this identity fails are exactly the cuts listed in [the output](witness_barrier_claudeopus55_r1.out). They are whole $\pi$-orbits, as follows:

   | witness | failing orbits |
   |---|---|
   | eight witnesses | one orbit each: $0123$, $0124$, $0126$, $0127$, $0135$, $0147$, $0235$, $0236$ |
   | four witnesses | one pair each: $\{0134,0145\}$, $\{0145,0367\}$, $\{0134,0136\}$, $\{0136,0367\}$ |

   The cycle cut $0246$ is flat for all twelve.

These results agree with the earlier independent replays ([review_exact_claudeopus55_r1.out](../../l3-certified-53689d8c/C3/review_exact_claudeopus55_r1.out), [witnesses_claudeopus55_r1.out](../../l3-certified-53689d8c/C3/witnesses_claudeopus55_r1.out)). The flatness and twist checks here, however, do not use floating point or the earlier numerical $K$ step.

**From $\varphi$ to $V$ (proved).** $P_X$ is Hermitian, squares to $I$ and is traceless. Hence it has eigenvalues $\pm1$, each of multiplicity two. By the spectral theorem, $K_XP_XK_X^\dagger=D$ for a unitary $K_X$. Set $\mathcal K=\bigotimes_{s\in\{0,4,2,6\}}K_A\otimes\bigotimes_{s\in\{1,3,7,5\}}K_B$. Then:

- $\mathcal K$ commutes with $P_\pi$, because $P_\pi$ permutes the sites inside each cycle and $\mathcal K$ uses one fixed unitary per cycle.
- $\mathcal K(P_A)_0(P_B)_1\mathcal K^\dagger=D_0D_1$.
- Therefore $\psi_w=\mathcal K\varphi/256$ is a unit vector with $T\psi_w=-i\psi_w$.

$\mathcal K$ is a product of single-site unitaries, so every reduced spectrum of $\psi_w$ equals that of $\varphi/256$. In particular, $\psi_w$ is flat on exactly the same sets.

**Theorem 2.** Let $\mathcal C$ be an orbit set used by the degree-lift flatness rows of any finite row family of the lift. If $\mathcal C\not\supseteq I_0$ and $\mathcal C\not\supseteq I_1$, the family has an exact feasible point and no separator.

*Proof.* The script also enumerates every inclusion-minimal orbit set meeting all twelve failure sets: the only ones are $I_0$ and $I_1$, and their intersection is $E$. If $\mathcal C$ contains neither, it misses some failure set $F$ entirely. The witness $\psi_w$ for that $F$ is then flat on all of $\mathcal C$ and on every set of size at most 3. Lemma 1 applies. $\square$

**Robustness.** The script also forms the images of the failure sets under the normalizer $N(\langle\pi\rangle)\le S_8$, which has order 64. The image family is the same twelve sets, so the barrier is not an artefact of the choice of representatives. The relabelled vectors are again sector vectors, by the following argument.

- If $g\pi g^{-1}=\pi$, then $P_gTP_g^{-1}=D_{g0}D_{g1}P_\pi$. Here $g$ sends $\{0,1\}$ to one site in each cycle. Conjugation by $D_0$ gives $D_0TD_0=D_4D_1P_\pi$, so moving each $D$ along its cycle is a diagonal $\pm1$ gauge. Thus $P_gTP_g^{-1}$ is gauge-equivalent to $T$.
- If $g\pi g^{-1}=\pi^{-1}$, use $\bar\psi$: the same computation gives $T^{-1}$ up to gauge, and $\bar\psi\in\ker(T-i)$.

Both maps preserve flatness up to relabelling.

**Corollary 3 (what the plan's suggested comparisons can do).** Take any row family whose flatness or sewing uses only the cycle cut together with the side-exchanged cuts $0127$ and $0235$. It may have any twists, Paulis, number of replicas and mixed rows. Such a family has an exact feasible point: the witness failing only $0123$ realizes it. The same holds for families built on one cut $S$ together with its images under the half-twists $R_A^a$. For example, $S=0127$ gives the cuts $\{0127,0235\}$.

So the "cycle cut plus $0127$, $0235$" start of the plan cannot by itself produce a separator. Any separator must contain, all at once, flatness rows for at least ten mixed orbits.

**Lemma 3 (patching; proved; a further necessary condition).** Suppose the rows of a family split into groups $R_1,\dots,R_m$ such that the following hold.

- Each group's rows, including its Gram entries, are polynomial functions on $V$ lying in $\mathbb C1\oplus W_j$.
- The sum $\mathbb C1+\sum_j W_j$ is direct, as a space of functions on $V$.
- Each group's flatness orbits miss some failure set.

Then the family is feasible.

*Proof.* Define $\ell(c+\sum_jw_j)=c+\sum_j w_j(\psi_{w(j)})$, where $\psi_{w(j)}$ is a witness for group $j$. Each group's Gram matrices and flatness rows are evaluated at an actual witness, which is flat where required. A valid identity $\sum_j w_j+c=0$ on $V$ forces each $w_j=0$ and $c=0$ by directness, so $\ell$ respects it. $\square$

Thus a separator must also *couple* the cut-wise families through shared functions on $V$. This means, for example, three-copy networks in which sewings across different orbits occur in one connected network, or identities linking them. Blocks of cyclic words, one cut at a time, that share no functions cannot work. Lemma 3 states a condition and does not assert the directness of any particular family; directness was not checked here.

## 3. An exact all-orbit, sector-sensitive mixed sub-test (computer-assisted exact)

Fix the second replica to be idle. Put $g(S)=\operatorname{Tr}((\rho\otimes\bar\rho)F_S)=\operatorname{Tr}(\rho_S\rho_S^{\mathsf T})$, where $F_S$ swaps replicas 1 and 3 on the sites $S$. This is the mixed functional on $F_S\otimes I_{(2)}$. The following are valid for an AME $\psi\in V$ (proved):

- **(a)** $g(S)=4^{-|S|}$ for $|S|\le4$, since $\rho_S=I/4^{|S|}$. This uses flatness on **all** 4-sets, so it is outside the scope of Theorem 2.
- **(b)** $g([8])=|\langle\psi|\bar\psi\rangle|^2=0$, because $\psi\in\ker(T+i)$ and $\bar\psi\in\ker(T-i)$ are eigenvectors of a unitary for different eigenvalues. This is the sector's $\psi$–$\bar\psi$ link in this family.
- **(c)** $g(\pi S)=g(S)$, because $T$ is real orthogonal, so $\rho\mapsto T\rho T^{\mathsf T}$ commutes with transposition.
- **(d)** $0\le g(S)\le\operatorname{Tr}\rho_S^2=4^{|S|-8}$ for $|S|\ge4$, by Cauchy–Schwarz for $\rho_S,\rho_S^{\mathsf T}\succeq0$ and complementary purities.
- **(e)** $\sum_S\big(\prod_{s\in S}\varepsilon_s\big)g(S)=\operatorname{Tr}\big((\rho\otimes\bar\rho)\bigotimes_s(I+\varepsilon_sF)\big)\ge0$ for all $\varepsilon\in\{\pm1\}^8$. This is the complete positivity of the mixed functional on the commutative site-local algebra $\bigotimes_sC[S_2]$.

**Proposition 4.** The rational point $g(S)=4^{-|S|}$ ($|S|\le4$), $0$ ($|S|=5$), $1/64$ ($|S|=6$), $1/32$ ($|S|=7$), $0$ ($|S|=8$) satisfies (a)–(e) exactly. The row values for $m$ minus signs are
$$843/128,\ 51/16,\ 299/128,\ 5/4,\ 91/128,\ 9/16,\ 27/128,\ 1/8,\ 43/128\qquad(m=0,\dots,8).$$
Constraint (b) has force here. The real-type values $g(S)=4^{-\min(|S|,8-|S|)}$ combined with $g([8])=0$ violate (e) at $m=6$ (value $-53/128$) and at $m=8$ (value $-125/128$). These values are in [the output](two_replica_mixed_claudeopus55_r1.out).

So the sector does constrain the transposed purities of 5-, 6- and 7-sets, but not enough to separate. This sub-test is only the two-replica marginal of the mixed family. It does not test the genuinely three-copy twisted rows.

## 4. Scope tested, and what remains

The following was tested exactly:

- **(T1)** The complete lift, with any rows, whenever its flatness rows avoid containing $I_0$ and $I_1$. It is feasible (Theorem 2).
- **(T2)** The two-replica mixed site-local family with all flatness and the sector zero. It is feasible (Proposition 4).

The following was **not** done:

- No three-copy Gram dictionary that uses flatness on a full hitting set was assembled or solved.
- The undecorated L3 point was not extended to the sector variables.
- No conclusion is drawn about the hard sector SDP.

A separator, if one exists, must contain all of the following:

1. Degree-lift or sewing rows on all eight orbits of $E$ and on $\{0134,0367\}$ or $\{0136,0145\}$ (Theorem 2).
2. Rows that couple these cuts, in the sense of Lemma 3.
3. Rows beyond the two-replica site-local family (Proposition 4).

The natural next family consists of connected three-replica networks of cross-cut words. An example is $\operatorname{Tr}\big(M^{(S)}_{a}M^{(S)\dagger}_{0}\,M^{(S')}_{b}M^{(S')\dagger}_{c}\cdots\big)$, built from flattenings of $R_A^x\psi$ across *different* cuts $S,S'$, with the twist labels retained. Their sewing reductions must be computed network by network. Feasibility controls are cheap via Lemma 1 for any subfamily missing a failure set. Any candidate separator must be checked against all twelve witnesses before an exact Farkas verification is attempted.

C3 and the existence of AME(8,4) remain open.

## Replay

From this folder:
```powershell
$py = 'C:\Users\hazelmak\AppData\Local\Programs\PythonNuget312\tools\python.exe'
& $py -B .\witness_barrier_claudeopus55_r1.py | Tee-Object .\witness_barrier_claudeopus55_r1.out   # ~1 min
& $py -B .\two_replica_mixed_claudeopus55_r1.py | Tee-Object .\two_replica_mixed_claudeopus55_r1.out
```

## Sources

- P. Pandya, arXiv:2612.37243v1 (Dec 2026), §§2–3 and Appendix A: the ordinary/transposed families. It is used here only through the plan's L1–L2 formulation; no row of it is needed for Theorem 2.
- Witness records: [`../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py`](../../twisted-44-nogo-96644ba6/L3/transport_verify_r1.py) (data), originally from the twisted-plan L3 graph search.
- Sector conventions and S1: [`../../c3-structural-8e60bbc6/plan.md`](../../c3-structural-8e60bbc6/plan.md).
- Transposed purities and the shadow-type row (e) follow E. M. Rains, *IEEE Trans. Inf. Theory* **45** (1999) 2361, in the form of Huber–Eltschka–Siewert–Gühne, *J. Phys. A* **51** 175301 (2018).

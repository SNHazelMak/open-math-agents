# L3, round 1 (claudeopus55) — NOT proved, NOT refuted: equivalence, gauge, and three exact barriers

**Status (top line).** I do **not** prove L3 and I do **not** refute it. No counterexample
state is supplied (no `counterexample_claudeopus55_r1.npy` exists). What is delivered:

| # | Claim | Label |
|---|-------|-------|
| 1 | L3 ⇔ "no AME(8,4) state $2^{-8}\sum_x\zeta^{z_x}\lvert x\rangle$ with $\zeta=e^{2\pi i/M}$, $M=2^{65512}$" (flat modulus, dyadic phases) | **proved** (from L2's statement) |
| 2 | Gauge, Galois and symmetry invariances; the 25-label normalization of the hint is legitimate and is *all* the normalization the affine gauge gives | **proved** |
| 3 | **35-cut tightness:** for *every* cut $c$ there is a full-support labelling (values in $\{0,M/2\}$) passing the L2 test on all 34 cuts $\neq c$ (and both orientations) | **computer-assisted exact** (`graph34.py`, `graph34_output.txt`) |
| 4 | **LP barrier:** quantum MacWilliams identities + flatness + 4-uniformity + $0\le\lvert\langle E\rangle\rvert^2\le1$ admit an exact rational weight-enumerator solution; adding all Rains shadow inequalities (qubit-pair refinement) still leaves the LP feasible | 3-class without shadow: **computer-assisted exact** (`lp3.py`, `lp3_output.txt`); 6-class with shadow: **numerical** (`lp_flat.py`, `lp_flat_output.txt`) |
| 5 | Stabilizer-type labels (dyadic quadratic phases in bits, canonical $\mathbb Z_4$ graph labels) never pass all 35 tests | **literature-cited** (computer-assisted exact in the cited source) |

Consequences: L3 is a strict special case of the (open) non-existence of AME(8,4); a refutation of
L3 would construct an AME(8,4) state. Any proof of L3 must use all 35 cuts *jointly* (item 3) and
cannot follow from weight-enumerator/shadow linear constraints even after flatness is imposed (item 4).
These are obstructions to proof strategies, not evidence about the truth of L3.

A parallel round-1 attempt, [`proof_gpt63astra_r1.md`](proof_gpt63astra_r1.md) (reviewed as *gap*
in [`review_gpt63astra_r1.md`](review_gpt63astra_r1.md)), excludes several algebraic label families
(pairwise sign tables, graph sign × block phases, cubic-sign criteria, a low-bit condition). Items 3–4
here are complementary: they bound what *any* argument must use. I do not re-derive that file's results.

---

## 0. Setting

$Q=\{0,1,2,3\}$, $N=4^8=65536$, $k=256$, $C=Q^8$ (forced by $|C|=256k$ and $C\subseteq Q^8$).
L2 ([plan](../plan.md)) with $M=2^{N-24}=2^{65512}$: labels $z:Q^8\to\mathbb Z/M$; for one orientation
$(S,T)$, $|S|=|T|=4$, of each of the 35 cuts and each unordered pair $a\neq a'\in Q^S$, the histogram
$h_{a,a'}(t)=\#\{b\in Q^T: z_{(a,b)}-z_{(a',b)}=t\}$ must satisfy $h(t)=h(t+M/2)$ for all $t$.
(At full support every pair of rows has all $256$ columns in common.) L3 asserts that no $z$ passes all 35 tests.

## 1. Equivalence with flat dyadic AME(8,4) states (proved)

**Lemma 1.1.** Let $M'=2^{m}\ge 2$, $\zeta'=e^{2\pi i/M'}$, $h:\mathbb Z/M'\to\mathbb Z$. Then
$\sum_t h(t)\zeta'^t=0$ iff $h(t)=h(t+M'/2)$ for all $t$.

*Proof.* The minimal polynomial of $\zeta'$ over $\mathbb Q$ is $\Phi_{2^m}(X)=X^{M'/2}+1$
(irreducible: Eisenstein at 2 after $X\mapsto X+1$, as in L2; or the general irreducibility of
cyclotomic polynomials, e.g. S. Lang, *Algebra*, rev. 3rd ed., Thm VI.3.1). Put
$P(X)=\sum_{t=0}^{M'-1}h(t)X^t$. Modulo $X^{M'/2}+1$ we have $X^{t+M'/2}\equiv -X^t$, so
$P\equiv R:=\sum_{t<M'/2}(h(t)-h(t+M'/2))X^t$ with $\deg R<M'/2$. Since $P(\zeta')=R(\zeta')$
and $\zeta'$ has degree $M'/2$, $R(\zeta')=0$ iff $R=0$. ∎

**Proposition 1.2.** Put $\zeta=e^{2\pi i/M}$ and $\psi_z=2^{-8}\sum_{x\in Q^8}\zeta^{z_x}|x\rangle$.
Then $z$ passes all 35 L2 tests iff $\psi_z$ is AME(8,4) (every 4-site reduced state equals $I/256$).
Hence **L3 ⇔ there is no AME(8,4) state with all $|\psi(x)|=2^{-8}$ and all phases in
$\mu_M$** (equivalently, up to a global phase, in $\mu_{2^m}$ for some $m\le 65512$, since
$\mu_{2^m}\subseteq\mu_M$).

*Proof.* $\|\psi_z\|^2=4^8\cdot2^{-16}=1$. For the oriented cut $(S,T)$,
$\rho_S(a,a')=\sum_{b}\psi(a,b)\overline{\psi(a',b)}=2^{-16}\sum_b\zeta^{z_{(a,b)}-z_{(a',b)}}
=2^{-16}\sum_t h_{a,a'}(t)\zeta^t$. The diagonal is $2^{-16}\cdot256=1/256$. By Lemma 1.1 the
off-diagonal entries vanish iff the histogram test holds. So the test for $(S,T)$ is equivalent to
$\rho_S=I/256$. Then $\rho_T$ has the same nonzero spectrum (Schmidt decomposition) on a space of
dimension 256, so $\rho_T=I/256$ as well; the 35 tests cover all 70 four-sets. Conversely, a state
with $|\psi(x)|=2^{-8}$ and $\psi(x)=\lambda\zeta^{z_x}$ ($|\lambda|=1$) gives labels $z$, and the global
phase $\lambda$ does not affect $\rho_S$. ∎

*Remark.* For phases of order $2^m$ with $m>65512$, L2's two directions (whose proofs only use that
the modulus is a power of two) would transport them to $\mu_M$-labels; I do not need this.

*Consequence (proved).* If L3 were false, $\psi_z$ would be an AME(8,4) state, settling the open
problem `OpenQuantumProblem35.ame_8_4_open` positively. Proving L3 is weaker than proving
non-existence of AME(8,4); I know of no literature result covering it beyond item 5.

## 2. Invariances and the 25-label gauge (proved)

Let $G$ be the set of labellings passing all 35 tests.

1. **Affine gauge.** For $c\in\mathbb Z/M$ and $u_i:Q\to\mathbb Z/M$, $z'_x=z_x+c+\sum_i u_i(x_i)$.
   For rows $a,a'$ of $(S,T)$: $z'_{(a,b)}-z'_{(a',b)}=z_{(a,b)}-z_{(a',b)}+\sum_{i\in S}(u_i(a_i)-u_i(a'_i))$;
   the added term does not depend on $b$, so $h$ is translated and the antipodal symmetry is preserved.
   (Quantum-mechanically: a local diagonal unitary.)
2. **Normalization of the hint.** Choose $c=-z_0$, $u_i(0)=0$, $u_i(\lambda)=z_0-z_{\lambda e_i}$
   ($\lambda\in\{1,2,3\}$, $\lambda e_i$ the word with letter $\lambda$ at site $i$, 0 elsewhere). Then
   $z'_0=0$ and $z'_{\lambda e_i}=z_{\lambda e_i}-z_0+(z_0-z_{\lambda e_i})=0$: the 25 labels vanish.
   The gauge group $\{(c,u)\}$ has exactly $1+8\cdot3=25$ free parameters in $\mathbb Z/M$ and the
   map $(c,u)\mapsto(z'_0,z'_{\lambda e_i})$ is a bijection onto $(\mathbb Z/M)^{25}$ (triangular with
   unit diagonal), so after this normalization **no further affine gauge freedom is left**. The
   normalization only picks one representative per gauge orbit: $G\neq\emptyset$ iff some normalized
   labelling passes, and any partial result (e.g. Theorem 3.1) survives normalization by item 1.
3. **Galois.** For odd $j$, $z\mapsto jz$ maps $G$ to $G$: multiplication by $j$ is a bijection of
   $\mathbb Z/M$ with $j\cdot M/2\equiv M/2$, so it maps antipodal bin pairs to antipodal bin pairs.
4. **Symmetries.** Site permutations $\pi\in S_8$ (they permute the 35 cuts) and per-site letter
   permutations (they permute rows and columns within each cut) map $G$ to $G$. More precisely the
   test for cut $S$ on $z\circ\pi$ is the test for cut $\pi(S)$ on $z$ (orientation is immaterial by
   Proposition 1.2).

Hint assessment: the normalization is sound, but each test is a balance condition on 256 differences,
so no individual label is forced by finitely many tests near the zero word; item 3 below shows
that even 34 of the 35 tests together force no contradiction.

## 3. 35-cut tightness (computer-assisted exact)

**Theorem 3.1.** For every cut $c$ (of the 35) there is $z:Q^8\to\{0,M/2\}$ passing the L2 test on
the 34 cuts other than $c$, in both orientations.

*Construction.* Identify $Q$ with $\mathbb F_4=\{0,1,\omega,\omega^2\}$ ($0,1,2,3\mapsto 0,1,\omega,
\omega+1$), $\mathrm{Tr}(u)=u+u^2$. For a symmetric $\Gamma\in\mathbb F_4^{8\times8}$ with zero diagonal
put $f(x)=\mathrm{Tr}\big(\sum_{i<j}\Gamma_{ij}x_ix_j\big)\in\mathbb F_2$ and $z_x=(M/2)f(x)$.
With values in $\{0,M/2\}$, the test for rows $a\neq a'$ is $h(0)=h(M/2)$, i.e. the $\pm1$ rows
$(-1)^{f(a,\cdot)}$, $(-1)^{f(a',\cdot)}$ are orthogonal; for a whole cut it is $HH^{\mathsf T}=256I$
with $H_{ab}=(-1)^{f(a,b)}$ (which, $H$ being square, is equivalent to $H^{\mathsf T}H=256I$, the
reverse orientation). (Proof sketch of why this works, *not* needed for the exact check: $f(a,b)=
q_S(a)+q_T(b)+\mathrm{Tr}(a^{\mathsf T}\Gamma_{ST}b)$, and $\mathrm{Tr}(uv)$ is a nondegenerate
$\mathbb F_2$-bilinear form on $\mathbb F_4$; so $H$ is Hadamard iff $\Gamma_{ST}$ is invertible.)

`graph34.py` finds by a seeded hill climb (seed 0)

```
Gamma = [[0,3,2,2,2,1,0,0],[3,0,3,0,3,2,3,2],[2,3,0,2,3,2,2,2],[2,0,2,0,2,3,1,3],
         [2,3,3,2,0,2,3,1],[1,2,2,3,2,0,3,2],[0,3,2,1,3,3,0,0],[0,2,2,3,1,2,0,0]]
```

builds all $65536$ values of $f$, and checks $HH^{\mathsf T}=256I$ **in exact integer arithmetic** for
each of the 35 cuts and for the reverse orientations of the passing ones. Output
(`graph34_output.txt`): passes 34 of 35 cuts; the only failure is $\{0,1,3,5\}|\{2,4,6,7\}$.

*Transport to an arbitrary cut (proved).* $S_8$ acts transitively on the 35 unordered cuts. For a
target cut $c$, pick $\pi$ with $\pi(c)=\{0,1,3,5\}|\{2,4,6,7\}$; by §2.4 the labelling $z\circ\pi$
passes exactly the tests on the cuts $\pi^{-1}(c')$, $c'\neq\{0,1,3,5\}|\ldots$, i.e. all cuts except $c$.
The script also checks one such transport explicitly (failing cut moved to $\{0,1,2,3\}$). ∎

**Corollary 3.2 (proved from 3.1).** For every proper subfamily $\mathcal F$ of the 35 cuts there
is a labelling passing every test in $\mathcal F$ (take $c\notin\mathcal F$). Hence any refutation of
L3 must use the tests of all 35 cuts jointly; arguments confined to one cut (Walsh signs, cf. the
plan's endpoint check) or to any proper subfamily cannot prove L3. The example is a stabilizer (graph)
state, and 34/35 is the stabilizer ceiling recorded in the project
([`literature_tricks.md`](../../../literature_tricks.md), item on arXiv:2612.03319; consistent with
Ball–Moreno–Simoens, item 5).

## 4. Weight-enumerator LP barrier with flatness

### 4.1 Constraints (proved)

View $(\mathbb C^4)^{\otimes8}$ as 16 qubits, site $i$ = qubits $2i,2i+1$ (any bijection $Q\cong\{0,1\}^2$).
For a 16-qubit Pauli $E$ let $A_E=|\langle\psi|E|\psi\rangle|^2$; for a pure state these satisfy:

* (P) **purity / quantum MacWilliams** (Rains, *Quantum weight enumerators*, IEEE TIT 44 (1998)
  1388–1394): $A_E=2^{-16}\sum_F\chi(E,F)A_F$, $\chi=\pm1$ for commuting/anticommuting. Derivation:
  $\rho=2^{-16}\sum_F a_FF$, $a_F=\mathrm{Tr}(F\rho)\in\mathbb R$; $E\rho E^\dagger=2^{-16}\sum_F\chi(E,F)a_FF$;
  $\mathrm{Tr}(E\rho E^\dagger\rho)=2^{-16}\sum_F\chi(E,F)a_F^2$, and for pure $\rho$ the left side is $a_E^2$.
* (S) **shadow** (Rains, *Quantum shadow enumerators*, IEEE TIT 45 (1999) 2361–2366):
  $2^{-16}\sum_F(-1)^{\mathrm{wt}F}\chi(E,F)A_F=\mathrm{Tr}(E\rho E^\dagger\tilde\rho)\ge0$ with
  $\tilde\rho=Y^{\otimes16}\rho^{\mathsf T}Y^{\otimes16}\succeq0$, using $YF^{\mathsf T}Y=(-1)^{\mathrm{wt}F}F$.
* (B) $0\le A_E\le1$, $A_I=1$.
* (U) 4-uniformity: $A_E=0$ if $E\neq I$ is supported on $\le4$ sites ($\rho_S=I/256$ for $|S|=4$).
* (F) **flatness** (new ingredient): if $|\psi(x)|^2=4^{-8}$ for all $x$, then for every nonidentity
  $Z$-type $E=Z^\beta$, $\langle E\rangle=\sum_x|\psi(x)|^2(-1)^{\beta\cdot x}=0$. Moreover (Parseval,
  for fixed $X$-part $\alpha$: $\sum_\beta|\langle X^\alpha Z^\beta\rangle|^2=2^{16}\sum_x|\psi(x)\psi(x+\alpha)|^2=1$)
  for each site set $T$: $\sum\{A_E: E$ has a non-$Z$-type factor exactly on the sites of $T\}=3^{|T|}$;
  the exact solution below satisfies this (e.g. $|T|=1$: $A_{(1,6,1)}=24=8\cdot3$).

All of (P),(S),(B),(U),(F) hold for every state of Proposition 1.2.

### 4.2 Lossless symmetrization (proved)

Let $\mathcal G$ be generated by site permutations, the swap of the two qubits of a site, and per qubit
the map fixing $I,Z$ and swapping $X\leftrightarrow Y$ (the symplectic map $(x,z)\mapsto(x,z+x)$,
conjugation by the phase gate). $\mathcal G$ preserves $\chi$, Pauli weight, site support and the set
of $Z$-type Paulis, so (P),(S),(B),(U),(F) are $\mathcal G$-invariant and averaging a solution over
$\mathcal G$ gives a solution constant on orbits. The orbits are given by the per-site class counts
among $II$ (1), $\{IZ,ZI\}$ (2), $ZZ$ (1), $\{IX,IY,XI,YI\}$ (4), $\{ZX,ZY,XZ,YZ\}$ (4),
$\{XX,XY,YX,YY\}$ (4): 1,287 classes. For $F$ in a class, $\sum_{E\in\text{class}}\chi(E,F)$ depends
only on the classes (product of the per-qubit table $I:(1,1,1)$, $Z:(1,1,-1)$, $\{X,Y\}:(2,-2,0)$
against $F\in I,Z,\{X,Y\}$). Hence the per-Pauli LP is feasible iff the 1,287-variable class LP
of `lp_flat.py` is. Dropping (S), a coarser $\mathcal G'$ (stabilizer of the Lagrangian
$L=\{II,IZ,ZI,ZZ\}$ in $\mathrm{Sp}(4,2)$, wreath $S_8$) has per-site orbits $\{I\}$, $L\setminus I$,
$V\setminus L$ (sizes 1, 3, 12; transitivity on $V\setminus L$ via $\begin{psmallmatrix}I&B\\0&I\end{psmallmatrix}$,
$B$ symmetric), and the class transform is
$A(x,y,w)=4^{-8}A(x+3y+12w,\;x+3y-4w,\;x-y)$ (per-site character sums: e.g. for $F\in V\setminus L$,
$\sum_{E\in L\setminus I}\chi=-1$ because $F\notin L^\perp=L$).

### 4.3 Results

* **(computer-assisted exact)** `lp3.py 8 4 1` (45 variables, (P),(B),(U),(F)): HiGHS returns a vertex;
  the script re-solves its basis exactly over $\mathbb Q$ with SymPy and checks all equalities and
  bounds exactly. The exact solution (classes $(\#I,\#D,\#O)$, values $A$ summed over the class) is

  $A_{(8,0,0)}=1$; $A_{(0,0,8)}=6561$, $A_{(0,1,7)}=13104$, $A_{(0,2,6)}=11394$, $A_{(0,3,5)}=5664$,
  $A_{(0,4,4)}=2238$, $A_{(0,6,2)}=114$, $A_{(1,0,7)}=4392$, $A_{(1,1,6)}=7932$, $A_{(1,2,5)}=5920$,
  $A_{(1,3,4)}=1464$, $A_{(1,4,3)}=1248$, $A_{(1,5,2)}=20$, $A_{(1,6,1)}=24$, $A_{(2,0,6)}=1086$,
  $A_{(2,1,5)}=1552$, $A_{(2,2,4)}=1968$, $A_{(2,4,2)}=14$, $A_{(3,0,5)}=472$, $A_{(3,2,3)}=264$,
  $A_{(3,3,2)}=104$, all others $0$ (`lp3_output.txt`). So no Farkas certificate from (P),(B),(U),(F) exists.
* **(numerical)** `lp_flat.py 8 4 1 highs-ipm` (1,287 variables, (P),(S),(B),(U),(F)): feasible, max
  equality residual $2.1\times10^{-14}$, min shadow value $-4.3\times10^{-15}$, all variables $\ge0$
  (`lp_flat_output.txt`). Controls: without (F) the same LP returns the known AME(8,4) site-weight
  enumerator $(1,0,0,0,0,840,4620,21000,39075)$; for $n=6$ (AME(6,4), which has flat examples) it is feasible.
  I did not certify the shadow LP exactly; the claim "shadow + flatness do not exclude" is numerical only.

**Interpretation.** Flatness does not create a linear-programming obstruction; a proof of L3 must use
the *dyadic phase* structure (or non-linear, e.g. semidefinite, information), not just moduli. This
matches the project's earlier finding that diagonal LPs do not exclude AME(8,4)
([`dead_ends.md`](../../../dead_ends.md), "Sector-refined diagonal LP").

## 5. Subfamilies excluded by the literature (literature-cited)

* **Dyadic quadratic (stabilizer) labels.** Fix bijections $Q\cong\{0,1\}^2$ and let
  $z_x=(M/4)\big(\sum_p d_p x_p+2\sum_{p<q}\Gamma_{pq}x_px_q\big)$ with $d\in(\mathbb Z/4)^{16}$,
  $\Gamma$ binary (bits lifted to $\{0,1\}\subset\mathbb Z$). Then $\psi_z$ equals
  $\bigotimes_p S^{d_p}$ applied to the binary graph state of $\Gamma$ (since $i^{d_px_p}=(S^{d_p})_{x_px_p}$),
  a 16-qubit stabilizer state, and local unitaries preserve AME. Grouping qubits in pairs, an AME(8,4)
  stabilizer state is an $[[8,0,5]]_4$ stabilizer code, which does not exist: S. Ball, E. Moreno,
  R. Simoens, *Stabiliser codes over fields of even order*, arXiv:2401.06618 (binary correspondence
  §3.1, classification §5.2; computer-assisted in that paper; also recorded in
  [`literature.md`](../../../literature.md) item 9). So these labels fail at least one cut. The parallel attempt [`proof_gpt63astra_r1.md`](proof_gpt63astra_r1.md) §1 gives the
  stabilizer-distance argument in detail.
* **Canonical $\mathbb Z_4$ graph labels** $z_x=(M/4)\sum_{i<j}\Gamma_{ij}x_ix_j$ ($x_i\in\mathbb Z/4$):
  excluded for even $d$ and $4\mid n$ by Wójcik et al., arXiv:2603.18193, as recorded in
  [`literature_tricks.md`](../../../literature_tricks.md). I have not re-checked that paper.

## 6. What remains, precisely

L3 ⇔ (Prop. 1.2) non-existence of $\psi=2^{-8}\sum_x\zeta^{z_x}|x\rangle$ AME(8,4), $\zeta=e^{2\pi i/2^{65512}}$.
Any proof must (i) use all 35 cuts (Cor. 3.2), (ii) use more than flatness-refined weight
enumerators/shadows (§4), and (iii) go beyond stabilizer/graph phases (§5) and the algebraic families
of `proof_gpt63astra_r1.md`. A natural next exact test that is *not* covered here: the real case
$z\in\{0,M/2\}$ adds $A_E=0$ for all $E$ with an odd number of $Y$ factors; the corresponding
symmetry-reduced LP has 24,310 classes (per-site unordered pairs from $\{I,X,Y,Z\}$) and was not run.

## Files (all in this directory)

* `graph34.py` → `graph34_output.txt` — Theorem 3.1 (exact integer check of $HH^{\mathsf T}=256I$).
* `lp3.py` → `lp3_output.txt` — §4.3 exact rational point (run `python lp3.py 8 4 1`).
* `lp_flat.py` → `lp_flat_output.txt` — §4.3 numerical shadow LP (runs `6 3 1`, `8 4 0`, `8 4 1`, each with `highs-ipm`).

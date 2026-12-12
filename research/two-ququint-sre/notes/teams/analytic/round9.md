# Team analytic, round 9: does the round-8 zero face lift to bidegree (6,6)? (small localizing blocks)

**Result: negative, scoped.** I tested the small localizing blocks of a bidegree-(6,6) lift. They impose no condition on the 41-dimensional round-8 face beyond what round 8 already had, through every level I could compute.

* **What these blocks reduce to.** They reduce *exactly* to linear colon conditions: $L_4\perp (I_{6,6}:N^2)_{4,4}$. The proof is below.
* **Colon conditions computed.** Every colon condition I computed (mod two primes) is already implied by $L_4\perp I_{4,4}$:
  * $(I_{3,3}:N)_{2,2}$;
  * $(I_{4,4}:N)_{3,3}$, all sectors;
  * the twirl-invariant part of $(I_{5,5}:N)_{4,4}$.
* **What is still open.** The remaining small-block condition is $(I_{6,6}:N^2)_{4,4}$ beyond $(I_{5,5}:N)$. It was not completed because of its size.
* **No dual.** No dual was found, so there is no $\delta_0>0$.

**Claimed bound: $L = 1/13$** (no improvement).

## Setup

* **Local problem.** As in rounds 6–8, $V_{\ell_0}=\sum_{z\in\ell_0^\perp\setminus0}R_z^2$, where $R_z=|c(z)|^2-tN^2$ and $t=1/26$.
* **Complexification.** Write $\phi$ for $\bar\psi$ and treat it as an independent variable.
  * The rational generators are $E_{m,d,d'}=B_m(d,d')-tN^2([d=d']+[m=0][d=-d'])$, with $B_m(d,d')=\sum_{k,s}\psi_{k+m,s+d}\psi_{k,s-d}\phi_{k+m,s+d'}\phi_{k,s-d'}$.
  * There are 125 of them. They are given in `analysis/team_analytic_r9_common.py`, which verifies the identity $V=25(\|E_0\|^2+2\|E_1\|^2+2\|E_2\|^2)$.
  * Over $\mathbb Q(\omega)$ the $E$'s span the same space as the $R_z$ (at most 62 dimensions). Ideal membership over $\mathbb Q(\omega)$ is the same as over $\mathbb Q$, so the rational generators suffice.
* **Notation.**
  * $I=(E)$ is the ideal they generate, and $I_{k,k}$ is its bidegree-$(k,k)$ part.
  * $L_4$ is a point of the round-8 zero face: a 4-copy moment functional with $Y\succeq0$, $M_{22}\succeq0$, $L_4(N^4)=1$ and $L_4(V_h)=0$.
  * The face has dimension 41 and PPT kernel dimensions 12, 2, 2, 1.
* **Facts used.**
  * $L_4(R_z^2)=r_z^{T}M_{22}r_z\ge0$ for each $z$, and these sum to 0. So every $r_z\in\ker M_{22}$.
  * Hence $L_4(R_z\,\psi^a\phi^b)=0$ for every $(2,2)$ monomial. That is, $L_4\perp I_{4,4}$.

## Proposition: small localizing blocks of a (6,6) lift reduce to a linear colon condition

Let $L_6$ be a bidegree-(6,6) functional that contracts to $L_4$, meaning $L_6(N^2f)=L_4(f)$ for all $(4,4)$ forms $f$ (the DPS partial trace). Suppose its 3|3 moment matrix $M_{33}$, indexed by $(3,3)$ forms $q$ via $L_6(q\bar q')$, is PSD.

**(a) The residual-product rows are forced to zero.** Let $q_{iab}=R_i\psi_a\bar\psi_b$. Since $R_i$ is a Hermitian form, $\overline{q_{iab}}=R_i\psi_b\bar\psi_a$, and
$$\sum_{a,b}|q_{iab}|^2=R_i^2N^2.$$
So
$$\sum_{a,b}L_6(|q_{iab}|^2)=L_6(N^2R_i^2)=L_4(R_i^2)=0 .$$
Each term is a diagonal entry of $M_{33}\succeq0$, so each term is 0, and the whole row of $q_{iab}$ in $M_{33}$ vanishes: $L_6(q_{iab}\bar m)=0$ for every $(3,3)$ monomial $m$.

Every $(4,4)$ monomial has the form $\psi_a\bar\psi_b\cdot\bar m$. So **$L_6\perp I_{6,6}$**.

**(b) The constraints these rows impose.** Consider the block with rows $\{q_{iab}\}\cup\{N\mu:\mu\ (2,2)\ \text{monomial}\}$. Given (a), it equals $\mathrm{diag}(0,\,M_{22})$, because $L_6(N\mu\,\overline{N\mu'})=L_4(\mu\bar\mu')$. This matrix is PSD automatically.

So the only remaining requirement is that some linear $L_6$ exists with
$$L_6\perp I_{6,6}, \qquad L_6(N^2f)=L_4(f).$$
Such an $L_6$ exists iff $L_4$ vanishes on
$$(I_{6,6}:N^2)_{4,4}=\{f:\ N^2f\in I_{6,6}\}.$$
Necessity is immediate. For sufficiency, define $L_6$ on $I_{6,6}+N^2R_{4,4}$; it is well defined exactly when this holds. Then extend it arbitrarily, and Hermitian-symmetrise. The PSD condition for the small block holds by (b).

**(c) Necessary sub-conditions.**
* If $N\nu\in I_{k,k}$ for $k\le 5$, then $N^2\cdot\nu\cdot m\in I_{6,6}$ for every monomial $m$ of bidegree $(5-k,5-k)$.
* So each of the colons $(I_{3,3}:N)_{2,2}\cdot R_{2,2}$, $(I_{4,4}:N)_{3,3}\cdot R_{1,1}$ and $(I_{5,5}:N)_{4,4}$ lies in $(I_{6,6}:N^2)_{4,4}$.
* If such a colon equals the corresponding $I_{k-1,k-1}$, it gives nothing new, because $L_4\perp I_{4,4}$ already.

**(d) Reduction to invariant functionals.** Twirl $L_4$ over the diagonal group (row torus, characters $x$, $x^2$, $kx$) and over the 2000 permutations $(k,x)\mapsto(ck+e,sx+bk+a)$. These preserve $V$, $N$ and the span of the generators. The twirl of a liftable $L_4$ is liftable. So it is enough to test the projection $\pi$ of the colon onto invariants in the zero sector. This works because $\pi$ commutes with multiplication by $N$.

So in this small-block sense, the "selected witness" question is the same as the question for the whole face.

## Computations (all in `analysis/`, outputs saved next to each script)

All ranks are computed mod $p$ with rational generators ($t\mapsto 26^{-1}$). These are strong evidence, not proofs over $\mathbb Q$: a rank mod $p$ can be smaller than the rank over $\mathbb Q$.

| script | test | result |
|---|---|---|
| `team_analytic_r9_colon22.py` (.out) | $(I_{3,3}:N)_{2,2}$, all 16075 character sectors, $p=2^{31}-1$ | excess **0** in all sectors (26 s). The zero-row-charge span-$E$ dimensions 12/2/1 match the round-8 PPT kernels |
| `team_analytic_r9_colon33.py` (.out; `_small.out` = partial run) | $(I_{4,4}:N)_{3,3}$, 60 sector orbits under affine perms and the $\psi\leftrightarrow\phi$ swap, $p=2^{31}-1$ | excess **0** in all sectors. The largest sector is $\mu$ = 4025 and A-columns = 14025, with colon dimension 300 = $\dim I_{3,3}$ (706 s) |
| `team_analytic_r9_colon44inv.py` (.out) | invariant $(I_{5,5}:N)_{4,4}$: rows = 725 permutation orbits of the 1229305 zero-sector (5,5) monomials, 320525 columns $\pi(E_jm)$, 67 orbits of (4,4) monomials, primes 1000003 and 999983 | $\dim\pi(I_{4,4})=15$, $\dim\pi(I_{5,5})=115$, $\dim\pi(\text{colon})=15$, so excess **0** for both primes (69 s) |

**Consequence.** Through these levels, the small blocks of a degree-6 lift (and, by (c), the degree-5 "N-colon" part) put no new linear constraint on the round-8 face. In particular, the face points, including the round-8 rational witness, all survive these conditions.

The one remaining small-block condition is whether $(I_{6,6}:N^2)_{4,4}$ is strictly larger than $(I_{5,5}:N)_{4,4}$. Deciding this needs $(I_{6,6}:N)_{5,5}$. It is about 16 times larger:
* about $1.9\times10^7$ zero-sector monomials and about $10^4$ orbits;
* about $7.5\times10^6$ columns with up to 350 terms each.

That is roughly 1–2 h in the present numpy code, so it was not run within the 20-minute cap.

## Why an ideal-only (Nullstellensatz) certificate cannot appear at degree 6

The round-8 witness already shows rigorously that $N^4\notin I_{4,4}$.

For degree 6, count dimensions. The charge-zero $(k,k)$ parts have sizes about 7375, 274875, $7.3\times10^6$, $1.5\times10^8$ and $2.4\times10^9$ for $k=2,\dots,6$. So $\dim I_{6,6}\le 125\cdot\dim R_{4,4}^{(\text{sector})}$ covers only about 22% of the $(6,6)$ space, and $N^6\in I_{6,6}$ is implausible. This is a heuristic, not a proof.

So a degree-6 improvement would have to come from **positivity** in the large blocks: the full $M_{33}$ and $Y_6$ restricted to the complement of the $R$-products. Those blocks are far beyond exact verification at full size.

## Complexified variety (numerical only)

`team_analytic_r9_complexvar.py` (.out) treats $\psi$ and $\phi$ as independent and solves $\{R_z=0,\ N=1\}$ over $\mathbb C^{50}$.
* 400 random Levenberg–Marquardt (LM) starts gave a smallest residual² of $4.08\times10^{-4}$.
* The 5 exactly-zero Jacobian singular values are the $(\mathbb C^*)^5$ row-gauge directions.

`team_analytic_r9_complexvar_fromreal.py` (.out) starts from the real local optimum (residual² $1.2318\times10^{-4}$) with noise added and rebalances the gauge.
* Every one of 60 trials returns to $1.2312\times10^{-4}$.
* So the real optimum is (numerically) a local minimum in the complex directions too.

**Interpretation (not rigorous).** The complex variety appears to be empty. If so, the Nullstellensatz gives $N^K\in I$ for some $K$. Then $N^{2K}\le C\,\sum_z R_z^2\,(\cdot)$ on the sphere, which would *rigorously* give some $\delta_0>0$ after an exact ideal-membership certificate.
* $K$ is unknown. By the dimension count, $K>6$ almost certainly.
* This is a possible "reduction to a finite computation": a Gröbner basis of $I+(N-1)$ over $\mathbb Q$ in 50 variables. It looks very hard but is concrete.

## Rigor summary

* **Rigorous (proof above):** the small-block reduction of a (6,6) lift to $L_4\perp(I_{6,6}:N^2)_{4,4}$.
* **Rigorous (from round 8):** $N^4\notin I_{4,4}$.
* **Mod-$p$ evidence (not exact over $\mathbb Q$):** the colon results in the table.
* **Floating-point only:** the complex-variety LM runs.
* **No new lower bound.** **$L=1/13$.**

## Proposed scoped dead end

> Small localizing blocks ($R_i\psi_a\bar\psi_b$ rows and $N\cdot(2,2)$ rows) of a bidegree-(6,6) lift of the round-8 four-copy face reduce exactly to the linear condition $L_4\perp(I_{6,6}:N^2)_{4,4}$. The colons $(I_{3,3}:N)_{2,2}$, $(I_{4,4}:N)_{3,3}$ and invariant $(I_{5,5}:N)_{4,4}$ equal $I$ (mod p), so they add nothing. Do not re-test these. Any degree-6 gain must come from positivity of the large $M_{33}$/$Y_6$ blocks, or from $(I_{6,6}:N)_{5,5}$.

## Most promising next step

1. **Finish the last linear check.** Compute the invariant $(I_{6,6}:N)_{5,5}$, or directly $(I_{6,6}:N^2)_{4,4}$, using the same orbit and random-projection code (`team_analytic_r9_colon44inv.py`, `Sector(6)`):
   * vectorise the column generation better, or split it over generators across 4 processes;
   * the run is about 1–2 h, so it has to be split.
   * If the excess is positive, add the new linear constraints to the round-8 55-variable SDP and look for an exact dual.
2. **Positivity at degree 6, in a small symmetric sector.** Take the 3|3 PPT matrix restricted to the zero sector modulo $I_{3,3}$, with $Y_6$ invariant (about $10^4$ orbit variables). This is a mid-size SDP and could be the first true test of positivity at degree 6.
3. **Ideal-membership route.** Gröbner or linear-algebra ideal membership for $N^K$ in the zero sector at increasing $K$. The degree-6 rank tool above extends directly.

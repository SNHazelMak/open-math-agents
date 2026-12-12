# Team analytic, round 10: the invariant double colon $(I_{6,6}:N^2)_{4,4}$

**Result: rigorous negative (dead end for this direction).** Exactly over $\mathbb Q$,
$$\pi\big((I_{6,6}:N^2)_{4,4}\big)=\pi(I_{4,4})\qquad(\dim 15\text{ in the 67-dim invariant }(4,4)\text{ space}).$$
So the small localizing blocks of a bidegree-(6,6) lift add **no** linear constraint on the
round-8 local zero face. The strengthened local relaxation still has optimum $0$, so $\delta_0=0$
for it, and there is no improvement.

**Claimed bound: $L=1/13$ (unchanged).**

## What was computed (all in `analysis/`, each output saved next to its script)

| file | content |
|---|---|
| `team_analytic_r10_orbits.py` | Exact orbit canonical form for $G$ of order 2000, $(k,x)\mapsto(ck+e,sx+bk+a)$, on zero-sector $(n,n)$ monomials. Transport $A$ to its part-orbit representative, then minimise the code of $B$ over $\mathrm{Stab}(a_0)$. There is no hashing and no graph search. Orbit counts are 67, 725 and **10,265** for $n=4,5,6$; the zero-sector sizes are 67,625, 1,229,305 and 19,615,125. |
| `team_analytic_r10_columns.py` + `_columns_g{0..8}.out` | Bounded jobs, one per generator-orbit representative; each takes ≤31 s. They compute $\pi(26E_{\rm rep}\cdot m)$ for **all** $(4,4)$ multipliers $m$ of matching charge, between 54,725 and 67,625 per representative. Each column is made primitive and exact duplicates are removed, giving 2,290 distinct integer columns. This follows conference 9 step 5: $\pi(gE\cdot m)=\pi(E\cdot g^{-1}m)$. |
| `team_analytic_r10_repro.py/.out` | Exact reproduction with the same code, using FLINT `fmpz_mat.rank`: $\operatorname{rank}\pi(I_{4,4})=15$, $\operatorname{rank}\pi(I_{5,5})=115$ and $\operatorname{rank}[\pi(I_{5,5})\mid NR_{4,4}]=167$. These match the conference-9 values. |
| `team_analytic_r10_colon66_modp.py/.out` | Screen with $B=\pi(N^2\mu_0)$, one column per $(4,4)$ orbit. For $p=2^{31}-1$ and $10^9+7$: $\operatorname{rank}A=1912$, $\operatorname{rank}[A\mid B]=1964$, colon $=67-52=15$. |
| `team_analytic_r10_colon66_exact.py/.out` | **Certificate over $\mathbb Q$.** Runtime is 102 s. |

## Proof of the exact statement

Let $A$ be the $10143\times2290$ integer matrix of projected generator columns. All-zero rows of both $A$ and $B$ are dropped. Let $B$ be the $10143\times67$ matrix of the columns $N^2R_{4,4}^{\rm inv}$.

1. **Lower bounds on rank.** Over $\mathbb F_p$ with $p=2^{31}-1$, $\operatorname{rank}A=1912$ and $\operatorname{rank}[A|B]=1964$. A nonzero minor mod $p$ is a nonzero integer minor. Hence $\operatorname{rank}_\mathbb Q A\ge1912$ and $\operatorname{rank}_\mathbb Q[A|B]\ge1964$.
2. **Upper bound on $\operatorname{rank}_{\mathbb Q} A$.** Take the 378 non-pivot columns $c$ of the mod-$p$ RREF. For each $c$ the script reconstructs integers $d_c\neq0$ and $n_c$, supported on the 1912 pivot columns, by CRT over two primes and rational reconstruction. It then checks $d_c A_{:,c}=A_{:,\rm piv}n_c$ **in Python integers on every row**. The maximum height is 4,494,400.

   This gives 378 kernel vectors. Each has a distinct unit coordinate at its own non-pivot column, so they are linearly independent. Hence $\operatorname{rank}_\mathbb QA\le1912$, and so $\operatorname{rank}_\mathbb Q A=1912$.
3. **The colon is no larger than $\pi(I_{4,4})$.** The colon is the preimage of $\operatorname{span}A$ under $g\mapsto\pi(N^2g)$ on the 67-dimensional invariant space, so its dimension is $67-(\operatorname{rank}[A|B]-\operatorname{rank}A)$. By steps 1 and 2 this is at most $67-52=15$. (For the identification of the projected colon with this preimage, see conference 9, analytic step 5. The same argument applies with $N^2$ in place of $N$, because $\pi$ commutes with multiplication by $N$ and $\pi(I_{6,6})\subset I_{6,6}$.)
4. **Equality.** The ideal property gives $N^2I_{4,4}\subset I_{6,6}$, so $\pi(I_{4,4})$ lies in the colon. Its dimension is exactly 15 (reproduction). Therefore the colon equals $\pi(I_{4,4})$. ∎

## Consequence

The conference-9 reduction (analytic steps 2–4) applies here. Consider any invariant face functional $L_4$. For example, twirl the round-8 witness: this keeps it in the face, since $V$, $N$ and the generator span are invariant. Such an $L_4$ is already $\perp I_{4,4}$. It therefore extends to an $L_6\perp I_{6,6}$ with $L_6(N^2f)=L_4(f)$, and the small block $\operatorname{diag}(0,M_{22})$ is PSD.

So adding the linear six-copy kernel conditions and the small block to the local relaxation leaves the optimum at $0$. There are no new constraints to impose on the 41-dimensional face, and no $\delta_0>0$ can come from this route.

By conference-9 step 4, every sub-colon product of total degree 12 is also covered. As a by-product the computation re-derives $N^6\notin I_{6,6}$ (local), which is already known.

Not decided: positivity of the **full** $M_{33}$ block of a six-copy lift. Its rows include $(3,3)$ monomials other than $q_{iab}$ and $N\mu$. This is a genuine SDP feasibility question, not a linear one.

## Rigorous vs numerical
* Rigorous: the exact equality above. It rests on modular rank lower bounds together with 378 exactly verified integer kernel relations, plus the exact reproduction at degrees 4 and 5.
* Numerical: none used.

## Most promising next step
Test the full $M_{33}\succeq0$ lift of the invariant local zero face as an SDP. Use the 10,265 invariant $(6,6)$ orbit coordinates computed here. The 1912-dimensional $\pi(I_{6,6})$ must be killed, which leaves $10265-1912$ free invariant values before block constraints. Block-diagonalise by the torus characters.

Only an exactly verified infeasible dual (a positive margin) would yield $\delta_0>0$. If the twirled round-8 witness lifts to a feasible point, then the local six-copy route is also dead.

Do not recompute the invariant colon $(I_{6,6}:N^2)_{4,4}$, or the sub-colon products it contains. They are now settled exactly. Non-invariant versions are irrelevant here, because twirling preserves the face and the lift.

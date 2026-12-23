# Lodd4 — independent verification of the revision

**Verdict: `trivial_or_known`.** The revised Theorem Lodd4 (1)–(4) is mathematically correct. There is no fatal or serious proof gap. The entire obstruction follows immediately from the already verified **Lop2**, including a stronger version of the certificate inequality in its proof. The computations give useful examples, with several reporting errors below. Neither remaining alternative for the odd leaf is excluded.

## Numbered findings

1. **Serious for novelty, not for correctness.** In `g21/Lop2_gen.md`, §1, equations (1) and (2) already give the two rank estimates: in (2) put $t=0$, so $U=0$, $W=V$, $L=K$ and $\epsilon=0$. The central shifts there also give $a(\operatorname{Aut}P)\ge dr$. In §3, lines 203–210, for any hyperplane $H$ avoiding $\bar g$, Lop2 explicitly proves
   $$
   h\ge r-\operatorname{rank}(N_g|_{K^H})\ge r-\operatorname{rank}(N_g|_K)=r-\rho(g).
   $$
   The first inequality is proved there in the drop discussion, but its derivation uses **no** drop assumption; only the appended $h<r$ uses the drop. Choose the defining functional of $H$ normalized to take value 1 at $\bar g$. Passing to the unrestricted norm loses information. On a drop Lop2 even gives a restricted rank of at least $\delta$ for **every** such $H$. The centralizer and Jordan statements are immediate consequences, and the orbit assertion is just telescoping and squeezing $h$. In particular the relevance section's comparison to “Lop2's $h\ge r-\epsilon$” does not describe the prior result for $t=0$. Naming a convenient sufficient test is useful but not a new obstruction.

2. **Fixable — Check 2, line 122.** The 28 IDs in `g22/Lpg3_ids.g` are a partial list (see `g22/Lpg3_ver1.md`, finding 2). A fresh scan of all 504 groups at order 729 finds **30** with 3-group Aut. The missing IDs 414 and 467 have automorphism orders 2187 and 19683; both successors are certified and both have $S\nleq\Phi$. The complete counts are **30/30** certified and **8/30** with $S\le\Phi$. For the 40 specified order-2187 sources, successor orders are $3^8,3^9,3^{10},3^{11}$ with multiplicities **1, 6, 28, 5**, not just the last two orders. ID 119 alone gives $3^8$. All 40 are certified.

3. **Fixable — Check 3, line 124.** `Lodd4_lib.g` lines 139–165 selects **some** maximum $M\le\Phi$ if one exists. `Lodd4_check3b.g` prints `T0` whenever construction succeeds, not when `C.t=0`. The latter means **every** maximum is inside $\Phi$. For instance, independent enumeration of all subgroup classes of `SmallGroup(729,41)` gives maximum elementary order 27 with projection orders **both 1 and 3**. The actual counts in the three original samples are:

   | Source order | Sample | $t=0$ | Mixed: a maximum inside and another outside | Constructions |
   |---|---:|---:|---:|---:|
   | 729 | 28 | 15 | 12 | 27 |
   | 2187 | 40 | 39 | 1 (ID 170) | 40 |
   | 3125 | 60 | 17 | 12 | 29 |

   Thus all **96** successful constructions are valid, but only **71** have $t=0$. Step 2 only needs one such maximum, so this does not undermine the proof.

4. **Fixable — scope.** The explicit nontriviality hypothesis repairs the original theorem. Repeat it for the separate conjecture Lodd4-C and the small-order summary: literally $Q=1$ has $\operatorname{Aut}Q=1$ without a certificate. No objection to the intended nontrivial conjecture is claimed. The title “cut out” should not suggest an equivalence: a missing certificate is necessary for a drop, not proved sufficient.

5. **Cosmetic.** In the intersection argument “has order $p$” includes the identity and should read “has order dividing $p$.” With $c_m(x)=m^{-1}xm$, the stated coboundary sign is correct. The Lean blocks are schematic signatures, not a formal verification.

## Proof audit

* **Steps 0–1.** Inversion excludes nontrivial abelian groups. A central element of order $p$ outside $\Phi$ splits off using a maximal subgroup avoiding it, also giving an involution. Thus $S\le K$, $K^V=S$. Characteristicity and centralization by $\Phi$ give the asserted module, and $g^p\in\Phi$ gives nilpotence of $g-1$ of index at most $p$. All maxima contain $S$. The rank-$dr$ central shifts commute with the rank-$(a-r)$ inner image of $M$; their intersection kills the image of $M$ in $V$ and has dimension at most $(d-t(M))r$. This proves the cited estimate for each $M$.
* **Step 2.** If $M\le\Phi$, then $MK$ is elementary, so $K\le M$. The right cocycle law gives multiplicativity of $\tau_f$; it fixes $\Phi$ pointwise and acts identically modulo $\Phi$, so is invertible. Composition adds cocycles faithfully. Principal cocycles have dimension $k-r$, giving $\dim D=k-r+h$. Fixing $M$ implies commutation with $I_M$. Any $c_m\in D$ fixes $\Phi$ pointwise, hence $m\in M\cap Z(\Phi)=K$; conversely $[x,m]$ for $m\in K$ is the coboundary associated to $-m$. Subtracting intersection dimension $k-r$ yields $a-r+h$.
* **Step 3 and parts 1–3.** The hyperplane fixed space is invariant since $V$ is abelian. Its cyclic quotient norm is $(g-1)^{p-1}$; generator values run over the norm kernel and the quotient fixed space is $S$. Inflation is injective because any vector making the inflated cocycle principal must be fixed by $H$. This proves finding 1's inequality. A drop forces $t=0$ and $\delta\le r-h\le\rho(g)$ for every nonzero coset. This implies $C_P(K)=\Phi$, then $C_P(\Phi)=Z(\Phi)$. Each size-$p$ block contributes one to the norm rank and costs $p-1$ dimensions relative to its fixed line. No other block contributes.
* **Part 4.** Every edge satisfies the odd-Aut hypothesis. Nonnegative rank increments sum to zero by endpoint isomorphism, even for $n=1$. Hence equality everywhere, $t\le1$ since $r>0$, and $dr\le a$. For $t=0$ the construction forces $h\le r$ and a certificate gives the reverse. All three strictness tests follow.

## Verification record

`Lodd4_ver2.g` and `Lodd4_ver2.out`: one GAP 4.16.1 process, 900-second limit, trusted self-test and `AutSucc`, ending `SCREEN PASS`. The warnings about globals inside loop lambdas are parse-time warnings; those variables are assigned before evaluation. I reran the author's scan for all small orders in Check 1 except the order-2187 range, where I used IDs 1–160, limiting explicit hyperplane enumeration to $|V|\le27$. No violations. I reran all construction samples, retested the specified successors plus the missing two, and independently computed norm image sizes by iterating actual commutators on all elements of $K$ for the seven reported exceptions and two controls. Each exception had rank one on all eight nonzero cosets and even Aut order. `729.90` had $h=r=1$ and two zero norms; `729.31` had $h=3,r=1$ and eight zero norms. These checks agree with the supplied discriminating screens. No positive deficit or certified periodic orbit was tested; the proof, not the sample, supports those implications.

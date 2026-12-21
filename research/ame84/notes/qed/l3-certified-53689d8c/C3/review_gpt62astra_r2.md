# Review of `proof_gpt62astra_r2.md` (C3, round 2)

**Verdict: gap.** The document does not prove C3, and says so in its title, its first line and §8. No common real zero is exhibited, so it is not a refutation either. I found no error in the partial results after re-running every cited checker and adding independent checks of my own. Their stated scopes are accurate. The remaining system in §8 is exactly the C1/C2 system of `../plan.md`.

## 1. What C3 asks and what is delivered

C3 asks for a contradiction in the full C1 equality system (299,140 rows $q_w$, $V(I-iH)=I+iH$, the 15-gauge $H$ in 8,177 coordinates) on $3840/17\le\operatorname{tr}H^2\le65280$ with the C2 comparisons. The document proves:

* exclusion of AME vectors with exactly 512, or 514, nonzero physical amplitudes in this sector (support at least 516);
* a two-cut block-trace inequality, with an excluded example point on the shell;
* packing lower bounds on individually selected Pauli rows (ungauged slice), and a feasible 289,012-row subsystem on the actual gauged shell with full C2;
* diagonal (probability) relaxation bounds.

None of these excludes a generic dense point of the shell. **C3 remains open.** The hidden-hypothesis check is passed in the sense that every partial claim states its own extra hypothesis (support size, chosen basis, ungauged slice, diagonal relaxation). Nothing is claimed for the lemma as stated.

## 2. Re-runs (all with the specified interpreter)

| Script | Result | Matches saved `.out` |
|---|---|---|
| `audit512_gpt62astra_r2.py` (stdlib only, `-S`) | RUP refutation of 12,208 clauses in 208 steps; 16-word phase identity; 16 opposite cases; all 16 mod-3 identities | yes (`review_r2_rerun_audit512.out`, 84 s) |
| `shell_point_gpt62astra_r2.py` | all 16 C2 comparisons, exact | yes |
| `check_row_barrier_gpt62astra_r2.py` | 7,586 / 7,970 | yes |
| `check_gauged_rows_gpt62astra_r2.py` | five disjoint supersets [11,10,14,18,36]; 10,128 omitted, 289,012 retained | yes |
| `dense_diagonal_gpt62astra_r2.py` | $185/6029312$; LP witnesses 16/15, 48/49 | yes |
| `parity_overlap_gpt62astra_r2.py` | $71/26880$ | yes |

Each rerun output is saved as `review_r2_rerun_<stem>.out`, byte-identical to the prover's file (`fc.exe`).

## 3. Step-by-step checks

### §1 block-trace bound — correct (proved; my checks numerical)
* Choi overlap $t_k/256$, the bound $p\ge|t_k|^2/256^2$, the Hilbert–Schmidt Cauchy–Schwarz step against $|a\rangle\langle a|-I/256$ (norm $\sqrt{255}/16$), and Parseval $\max_k|t_k|^2\ge\sum_j|c_j|^2$ all check. With $e_C^2=\|MM^\dagger-I\|_F^2/256$ the constant is exactly $(256p-1)/\sqrt{255}$.
* Jensen step: $\operatorname{Re}\frac{1+ih}{1-ih}=1-\frac{2h^2}{1+h^2}$, and $h^2\mapsto h^2/(1+h^2)$ is concave, giving $(1-r)/(1+r)$. Hence $r_j\ge1/3$ follows.
* `review_r2_section1_check.py`/`.out` builds $U_0$ from `cayley.frame(4,2)`. It confirms Schmidt rank 1 of $U_0R^k$ across the 0127 cut ($A\{0,2\}\cup B\{0,2\}$) for even $k$ and across 0235 for odd $k$ (rank 256 on the other cut). It also spot-checks the inequality on random centralizing $V$.
* Example $H=R^4$: `review_r2_shell_gauge_check.py`/`.out` evaluates all 15 rows of `cayley.gauge(4,2)` at $H=R^4$ (all residuals 0) and confirms $\operatorname{tr}H^2=256$. The Cayley image is $V=iR^4$ (eigenvalues $h=\pm1\mapsto\pm i$). The exact C2 check reproduces, and $|c_j|=32$ gives $\sum|c_j|^2=8192>256$. The example is correct.

### §2–§5 512-word exclusion — correct (computer-assisted exact, independently re-derived logic)
* **External premises.** `aletheia/necessary-conditions/draft_2.md` Theorem 2 gives the unit-product overlap bound $7/2560$. `ad81df6b…/draft_2.md` Theorem 1 gives $d_{\min}\ge3$ under (S)+(P), and `review_2.md` lets it survive. The proof derives (S) from flatness at 512 (index-2 OA, $K_{2,2}$ cuts). Its phase equation is exactly (P), with $\phi$ real mod 4 and RHS 2, which matches the source's $\tfrac12$ mod 1. The citation is used within its hypotheses.
* **High-Walsh fiber facts and complement rule.** I rederived the support-size bookkeeping. For $(-1)^{t\cdot h+l_i}$ the smaller of $t,\bar t$ gives support at most 4. For the pair rule, the only surviving masks have $|t\cap S^c|=3$, which gives the sign flip. Both arguments are valid for the uniform measure on a strength-4 OA as well as for $|\psi|^2$.
* **CNF encoding** (`fixed_cnf`). Every clause family is a proved necessary condition:
  * distance-1 coarse words give physical distance 2;
  * two-digit cells hold 0 or 2;
  * the forced $(u,u)$ cells hold for $(0,1),(2,3)$;
  * physical rectangle closure among duplicates is a duplicate;
  * the coarse-high low-bit cap is 2.
  
  Variable sharing between $w$ and $\sigma w$ is handled correctly (tautologies dropped, duplicate literals collapse to the right constraint). The parity filter is the $T^2=\mu^2=-1$ sign $(-1)^{h(a)+h(b)+h(c)+h(d')}$. The 24 blocking clauses are exactly the labeled images under the stated equivalences. Those equivalences send $T\mapsto\pm T$, preserve $\mu^2=-1$, the even-$h$ condition and $\pi$-invariance, and are local unitaries/site permutations preserving AME and support size. The RUP checker is a self-contained unit-propagation check of every lemma, ending in the empty clause.
* **SMALL phase identity.** I recomputed the corners. The row/column pairing gives $\phi_x+\phi_t-\phi_y-\phi_z\equiv2$. With multipliers $(-1,-1,1)$ the phase coefficients vanish and the RHS is $-2\equiv2\pmod4$.
* **Opposite words (§4).** At an odd coarse pattern, $z_S=1$ on the duplicates. The complement rule then gives $z_S=-1$ on the even pattern reached by flipping $S^c$ (three coarse highs), so the low bits are opposite. The `opposite_cases` filters (balance, distance, $\pi$-closure, three $K_{2,2}$ tests with 8 disjoint 2-sets each used twice) are necessary.
* **Incidence count (§5.1).** $4\cdot128=512$ equal-digit incidences are split as 128 (duplicates), 0 (opposites and $\delta=4$) and 384 (the 384 words with $\delta=2$, each $e\le1$). So $e=1$ exactly. All $\delta=0$ fibers are saturated by $F$. This is correct.
* **Row/column rule (§5.2)** via $\pi^2$ transposition plus rectangle closure through the diagonal word $d(u)$: correct.
* **Pruning in `check_duals`.** Capacity removal and the rectangle requirement are sound. If row $a$ already has a mandatory partner $d$, the second column must be $d$; if column $b$ has a mandatory partner, the other row must be it. Passes are simultaneous, so soundness holds by induction from support $\subseteq$ cand.
* **Mod-3 certificate.** The cells used are 4-site cells (exactly 2 support words) and fiber/low-bit cells (exactly 2 by §2). Orbit coefficients are computed by direct evaluation, and each orbit is checked to lie wholly in cand. The RHS is $2\sum s-\sum_{F}\text{coef}$. The argument is valid for integer indicators.
* **514 corollary.** I re-derived the graph argument (identical column supports of a degree-2 row's neighbors; a second degree-2 row would span the two degree-3 columns; the exceptional component is $3\times3$; 253 is odd). The parity of the $\pi$-orbits holds because $\pi$-fixed words need $d(w)=-i$, which is impossible for a real sign. So at least 516 is proved.
* **Scope.** The exclusion is for the literal physical computational basis (and frames related by the allowed on-site relabelings), as stated. It is not a general 512-word AME(8,4) exclusion, and the document says so.

### §6 row packings and the 289,012-row control — correct as scoped
* The packing logic is right: a hitting set must have at least $\sum y$ elements, so any $\le7585$ rows miss some control. The independent checker reproduces this. The text correctly limits it to the ungauged slice and individual rows.
* For the gauged claim I checked `check_gauged_rows_gpt62astra_r2.py`:
  * the placements $(k,j)$ enumerate the $A$-shift and the simultaneous reversal, i.e. $G$ modulo the local $S^4$;
  * the type map (0 = I, 1 = D, 2 = commuting, 3 = anticommuting) and canonicalization under rotation and $D^{\otimes8}$ match on both sides;
  * the cut tables coincide (`transport_verify_r1.TESTS == pauli_rows.TESTS`, same `LABELS`);
  * flatness of 0127, 0235 and 0246 is asserted for every placement.
* Local conjugations that commute (or anticommute) with $D$ preserve the four operator spans and supports, so a type absent from $E$ has identically zero expectation along the compact orbit. The determinant maximizer over the orbit (which is closed under $G$) satisfies the C2 comparisons and, by C1's reviewed first-variation argument, the gauge and upper shell bound. Flat 0127 gives the lower bound. The conclusion (289,012 rows plus all non-Pauli constraints feasible; any 4 rows feasible) follows. It is correctly called a positive control.

### §7 diagonal relaxation — correct (computer-assisted exact)
* **Admissible words.** The 13 classes sum to 32,640 = 32,768 even-$h$ words minus the 128 wrong-sign duplicates. This is consistent with orbit consistency: length 4 needs even $h$; length 2 needs $T^2$ sign $-1$; length 1 is impossible.
* **Transitivity**, which is needed for class averaging to stay within the relaxation, is confirmed independently by `review_r2_transitivity_check.py`/`.out`. Union-find under the stated generators gives exactly one orbit per class, for all 14 even-$h$ classes, including the forbidden one.
* **Majorant LP.** `parity_overlap` checks the rational majorant against every admissible $(a,b')$ with exact `Fraction` arithmetic. The moment formula $\mathbb E\binom a i\binom{b'}j=\binom8i\binom{8-i}j4^{-i-j}$ holds for $i+j\le4$ by 4-site flatness.
* **Equal-modulus corollary.** $\lambda\le120$ follows from $16/15$. Evenness of $\lambda$ follows from the all-zero high fiber having $2\lambda$ words in length-4 orbits. Both are correct.

## 4. Minor remarks (no effect on the verdict)
* §1 is labeled "Proved" without a dedicated script for the product structure of $U_0R^k$. My numerical check confirms it, and it is evident from the monomial pair structure in `cayley.frame`. The gauge check at $H=R^4$ was not in the prover's `shell_point` script; I supplied it.
* The 516 bound and the §5 certificates depend on the two external reviewed theorems above. Both are cited precisely, with the correct hypotheses.

## 5. Exact remaining system
The remaining system is unchanged from `../plan.md` C3: $q_w(V)=0$ for all 299,140 $w\in W$, $V(I-iH)=I+iH$ (16,384 real equations), $H$ in the 8,177 gauge coordinates, and $3840/17\le\operatorname{tr}H^2\le65280$, optionally with $b_g\ge0$ for $g\in G$. The proved necessary conditions may be added: the §1 block bound, physical support $\ge516$, $\sum p_w^2\ge185/6029312$, and $p_w\le71/26880$. No certificate for this set exists yet.

## Files added by this review
`review_r2_rerun_{audit512,shell_point,check_row_barrier,check_gauged_rows,dense_diagonal,parity_overlap}.out`, `review_r2_section1_check.py/.out`, `review_r2_shell_gauge_check.py/.out`, `review_r2_transitivity_check.py/.out`.

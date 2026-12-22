# S2 — Rank-two alternating rewiring: proof (prover claudeopus55, round 1)

**Verdict: S2 is true. Status: proved** (elementary multilinear algebra; no hypothesis on $\psi$).
An optional exact machine check of the key operator identity (**computer-assisted exact**) and a random-diagram sanity control (**numerical**, not used in the proof) are in
`check_s2_claudeopus55_r1.py`, with output `check_s2_claudeopus55_r1_output.txt` (both in this folder).
No counterexample exists, so no `.npy` is supplied.

**Scope warning.** S2 is an identity valid for *every* tensor $\psi\in(\mathbb C^4)^{\otimes 8}$ (not only AME vectors, not only vectors in $V=\ker(T+iI)$). By itself it therefore excludes nothing; it is only a relation to be combined with S1 in the (open) certificate S3. Nothing here proves C3.

---

## 1. Setting and precise statement

Conventions are those of `../plan.md` ("Diagram conventions"). Local dimension is $4$, $D=\operatorname{diag}(1,1,-1,-1)$, and for $\varepsilon\in\{1,-1\}$
$$
E_\varepsilon=\tfrac12(I+\varepsilon D),\qquad
E_{+1}=\operatorname{diag}(1,1,0,0),\quad E_{-1}=\operatorname{diag}(0,0,1,1).
$$
Write $e_\varepsilon(x)\in\{0,1\}$ for the diagonal entries of $E_\varepsilon$ and $S_\varepsilon=\{x: e_\varepsilon(x)=1\}$, so $S_{+1}=\{0,1\}$, $S_{-1}=\{2,3\}$, $|S_\varepsilon|=2=\operatorname{rank}E_\varepsilon$.

A closed diagram $\Gamma$ has ket vertices (copies of $\psi$) and bra vertices (copies of $\bar\psi$), each with eight ports, and edges joining ports, an edge with source port carrying index $x$ and destination port carrying index $y$ contributing the factor $M_{y,x}$, where $M$ is its label ($I$, $D$, or — for the purposes of the rule — $E_\varepsilon$, understood as $\tfrac12(I+\varepsilon D)$ expanded linearly). Detached loops contribute $\operatorname{tr}M$. The evaluation $\langle\Gamma\rangle_\psi$ is the sum over all port indices of the product of all vertex coefficients and all edge factors. Since every vertex carries finitely many ports with indices in $\{0,1,2,3\}$, this is a finite sum, and $\langle\cdot\rangle_\psi$ extends linearly to formal $\mathbb Q(i)$-combinations.

**Lemma S2.** Let $\Gamma$ be a closed diagram and let $w_1,w_2,w_3$ be three distinct (port-to-port) edges of $\Gamma$, with sources $u_1,u_2,u_3$ and destinations $v_1,v_2,v_3$. For $\sigma\in S_3$ and $\ell=(\ell_1,\ell_2,\ell_3)\in\{0,1\}^3$ let $\Gamma_{\sigma,\ell}$ be the diagram obtained by deleting $w_1,w_2,w_3$ and inserting edges $u_j\to v_{\sigma(j)}$ labelled $D^{\ell_j}$ ($j=1,2,3$), all other edges, labels and loops unchanged. Put
$$
\mathcal A_\varepsilon(\Gamma;w_1,w_2,w_3)
=\sum_{\sigma\in S_3}\operatorname{sgn}\sigma\;\sum_{\ell\in\{0,1\}^3}\frac{\varepsilon^{\ell_1+\ell_2+\ell_3}}{8}\,\Gamma_{\sigma,\ell}
$$
(48 formal terms before collecting; coefficients in $\{\pm\tfrac18\}$). Then $\langle\mathcal A_\varepsilon\rangle_\psi=0$ for every $\psi\in(\mathbb C^4)^{\otimes 8}$ and both $\varepsilon=\pm1$.

The $(\sigma=\mathrm{id},\ell=0)$ term is $\Gamma$ itself when the marked wires were identity-labelled, which is the convention of the plan; the lemma holds whatever the original labels of the marked wires were, since those labels are discarded.

## 2. Proof (proved)

**Step 1: cut the three marked wires.** Let $N\in(\mathbb C^4)^{\otimes 6}$ be the open tensor obtained from $\Gamma$ by removing $w_1,w_2,w_3$ and leaving the six ports $u_1,u_2,u_3,v_1,v_2,v_3$ free:
$$
N_{a_1a_2a_3,\,b_1b_2b_3}=\sum_{\text{all other port indices}}\ \prod_{\text{vertices}}(\text{coefficient})\prod_{\text{unmarked edges}}(\text{label entry})\prod_{\text{loops}}\operatorname{tr}(\text{label}),
$$
with the index at $u_j$ fixed to $a_j$ and at $v_j$ fixed to $b_j$. Because the three wires are distinct edges, the six ports are distinct, so this is well-defined; it does not matter whether some of the ports lie on the same vertex. $N$ depends on $\psi$, on the unmarked part of $\Gamma$, and on nothing else. Every $\Gamma_{\sigma,\ell}$ has the same unmarked part, so by the definition of evaluation (grouping the sum over indices according to the six marked-port indices)
$$
\langle\Gamma_{\sigma,\ell}\rangle_\psi=\sum_{a,b\in\{0,..,3\}^3}N_{a,b}\prod_{j=1}^3 (D^{\ell_j})_{b_{\sigma(j)},a_j}.
$$

**Step 2: collect the 48 terms.** By linearity, and since $\prod_j\tfrac12\big(I+\varepsilon D\big)_{y_j,x_j}=\sum_{\ell}\tfrac{\varepsilon^{|\ell|}}8\prod_j(D^{\ell_j})_{y_j,x_j}$ (multilinear expansion of a product of three sums),
$$
\langle\mathcal A_\varepsilon\rangle_\psi=\sum_{a,b}N_{a,b}\,K_{b,a},\qquad
K_{b,a}:=\sum_{\sigma\in S_3}\operatorname{sgn}\sigma\prod_{j=1}^3(E_\varepsilon)_{b_{\sigma(j)},a_j}.
$$
It therefore suffices to prove $K_{b,a}=0$ for all $a,b\in\{0,1,2,3\}^3$ (an operator identity on $(\mathbb C^4)^{\otimes3}$, independent of $\psi$ and of $\Gamma$).

**Step 3: $K\equiv0$.** Since $E_\varepsilon$ is diagonal, $(E_\varepsilon)_{y,x}=\delta_{y,x}\,e_\varepsilon(x)$, hence
$$
K_{b,a}=e_\varepsilon(a_1)e_\varepsilon(a_2)e_\varepsilon(a_3)\;\sum_{\sigma\in S_3}\operatorname{sgn}\sigma\prod_{j=1}^3\delta_{b_{\sigma(j)},a_j}.
$$
*Case (i): $a_1,a_2,a_3$ pairwise distinct.* Then $\{a_1,a_2,a_3\}$ has three elements and cannot lie inside the two-element set $S_\varepsilon$ (pigeonhole). So some $e_\varepsilon(a_j)=0$ and $K_{b,a}=0$.

*Case (ii): $a_j=a_k$ for some $j\neq k$.* Let $\tau=(j\,k)$. The map $\sigma\mapsto\sigma\tau$ is a fixed-point-free involution of $S_3$ with $\operatorname{sgn}(\sigma\tau)=-\operatorname{sgn}\sigma$. Substituting $m=\tau(i)$,
$$
\prod_{i}\delta_{b_{\sigma\tau(i)},a_i}=\prod_m\delta_{b_{\sigma(m)},a_{\tau(m)}}=\prod_m\delta_{b_{\sigma(m)},a_m},
$$
because $a_{\tau(m)}=a_m$ for every $m$. So the terms for $\sigma$ and $\sigma\tau$ are equal with opposite signs, and the alternating sum vanishes; $K_{b,a}=0$.

The two cases exhaust $\{0,..,3\}^3$, so $K\equiv0$ and $\langle\mathcal A_\varepsilon\rangle_\psi=0$. $\blacksquare$

**Equivalent formulation.** With $(P_\sigma)$ the permutation of tensor factors, Step 3 says $\sum_\sigma\operatorname{sgn}\sigma\,P_\sigma E_\varepsilon^{\otimes3}=6\,\mathrm{Alt}_3\,E_\varepsilon^{\otimes 3}=0$: $\mathrm{Alt}_3$ commutes with $E_\varepsilon^{\otimes3}$, maps $\operatorname{im}E_\varepsilon^{\otimes 3}=(\operatorname{im}E_\varepsilon)^{\otimes3}$ onto $\bigwedge^3\operatorname{im}E_\varepsilon=0$ (as $\dim\operatorname{im}E_\varepsilon=2<3$), and $E_\varepsilon^{\otimes3}$ kills the complement. This is the argument sketched in the plan; Steps 1–3 make it explicit at the level of diagram evaluation.

## 3. Conventions that do not matter (proved)

1. **Inverse permutations.** Using $u_j\to v_{\sigma^{-1}(j)}$ instead re-indexes the sum by the bijection $\sigma\mapsto\sigma^{-1}$, with $\operatorname{sgn}\sigma^{-1}=\operatorname{sgn}\sigma$: the same formal combination.
2. **Renumbering the marked wires** by $\rho\in S_3$ (applied to both $u$ and $v$): the term $\sigma$ becomes $u_m\to v_{\rho\sigma\rho^{-1}(m)}$ with sign $\operatorname{sgn}\sigma=\operatorname{sgn}(\rho\sigma\rho^{-1})$: the same combination. Re-pairing sources and destinations differently multiplies the whole combination by $\pm1$; it still evaluates to $0$.
3. **Orientation.** $I$, $D$, $E_\varepsilon$ are diagonal, hence symmetric, so reversing any edge does not change evaluations. If all three marked wires join ket to bra, orient them ket $\to$ bra; then every $\Gamma_{\sigma,\ell}$ is again a legal closed diagram in the sense of the plan (each ket port joined to exactly one bra port), and the vertex counts are unchanged. If one orients them inconsistently (sources of mixed ket/bra type), some $\Gamma_{\sigma,\ell}$ join ket to ket; these are no longer diagrams in the plan's class, but the proof above (which never used ket/bra types) still shows that the corresponding index contraction vanishes. For use inside S3, orient consistently.
4. **Unmarked wires** may carry $I$ or $D$, there may be detached loops, and any number of vertices; all of this is absorbed into $N$.

## 4. Dimension sensitivity and consistency control

* **The rank is essential (proved).** If $E_\varepsilon$ is replaced by a diagonal projector of rank $r\ge3$, Case (i) fails: e.g. $a=(0,1,2)$, $b=a$, gives $K_{a,a}=1\neq0$ for $\operatorname{diag}(1,1,1,0)$. Hence S2 is not a consequence of dimension-free relations: in the $d=2^m$ barrier construction of `../plan.md` the analogous projectors $(I\pm D)/2$ have rank $d/2>70$, so the operator identity $\sum_\sigma\operatorname{sgn}\sigma\,P_\sigma E_\varepsilon^{\otimes3}=0$ is false there (it is the same Case (i) example). Whether particular diagram evaluations on those states happen to vanish is not claimed. The machine check reports 144 (for $I$) and 36 (for the rank-3 projector) nonzero entries of the alternating operator, versus 0 for $E_{\pm1}$.
* **Normalization control (proved, AME hypothesis used only here).** Let $\Gamma$ be three disjoint ket–bra pairs, each pair joined by eight identity wires on equal sites, and mark one wire on each pair (any sites). For a unit vector whose one-site marginals are $I/4$ (true for AME), cutting the marked wire of a pair leaves the one-site marginal $\rho=I/4$, so the term $\sigma$ (with all labels $E_\varepsilon$) evaluates to $\prod_{c}\operatorname{tr}\big((\rho E_\varepsilon)^{|c|}\big)=\prod_c 2\cdot4^{-|c|}=2^{\#\mathrm{cycles}(\sigma)}4^{-3}$, the product over cycles $c$ of $\sigma$. Summing: $4^{-3}\big(2^3-3\cdot2^2+2\cdot2\big)=4^{-3}(8-12+4)=0$, as S2 predicts and as stated in the plan. This is consistent but separates nothing.
* **Computer-assisted exact:** Part A of the script computes all $64\times64$ entries of $K$ and of its unexpanded 48-term form, for $\varepsilon=\pm1$, with rational arithmetic: all are $0$.
* **Numerical (sanity only):** Part B evaluates the 48-term combination on random normalized complex $\psi$ and random two-ket/two-bra diagrams (16 wires, random $I/D$ labels, three random marked wires, including mixed-orientation cases); $|\text{sum}|/\max|\text{term}|\le 4.9\times10^{-15}$ while individual terms are $\sim10^{-6}$.

## 5. What S2 does and does not give

* It is a genuine ququart-specific relation ($\operatorname{rank}E_\varepsilon=2$, i.e. $d/2=2$), not implied by S1, and so it escapes the dimension-free barrier in `../plan.md`.
* It holds for every $\psi$, so it contributes to C3 only in combination with S1 (sewing uses AME flatness; rotation uses $T\psi=-i\psi$), as in the proposed certificate S3, which remains **open**. No claim is made here that such a combination exists.

## References

* Standard fact used (with self-contained proof above): $\bigwedge^k W=0$ when $k>\dim W$; see e.g. S. Lang, *Algebra*, rev. 3rd ed., GTM 211, Springer (2002), Ch. XIX (“The alternating product”).
* Context only: E. M. Rains, *IEEE Trans. Inf. Theory* **45** (1999) 2361–2366, arXiv:quant-ph/9611001; F. Huber, O. Gühne, J. Siewert, *Phys. Rev. Lett.* **118**, 200502 (2017), arXiv:1608.06228. Neither paper states S2; it is used here as an independent exact identity.

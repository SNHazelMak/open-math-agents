# Review of `S3/proof_gpt63astra_r2.md` (independent verifier, round 2)

**Verdict: gap.** The document does not prove or refute S3. I found no error in the partial results it labels as proved.

**Target lemma (S3, `../plan.md`):** the empty diagram $1$ lies in the $\mathbb Q(i)$-span $\mathcal R$ of the formal relations S1.1, S1.2 and S2.

## 1. What is claimed

The first line of the document says **"Status: open."** Section 6 repeats it: "have not proved $1\in\mathcal R$". There is no finite certificate, so the verdict cannot be "accept". There is no complex point of the system in §1 and no physical AME vector, so it cannot be "refuted". The remaining question is whether the partial results are correct. They are:

- **(R1)** A rank bound on four high fibers, valid for complex points. As a consequence, S3 is equivalent to $\mathcal B_{\{0,1\}}\subseteq\mathcal R$.
- **(R2)** A physical support bound: $|\operatorname{supp}|\notin(512,520)$. With the reviewed 512 exclusion this gives $|\operatorname{supp}|\ge 520$.

Neither one is S3. The document says so explicitly.

## 2. Scripts

The proof cites **no** scripts and says that no computation is used. I checked that no step depends on one. My own checks are in `review_checks_gpt63astra_r2.py`, with output in `review_checks_gpt63astra_r2.out`. The result is **ALL PASS**. Every check is exact except the one marked NUMERICAL.

**Exact checks:**
- $T^4=D^{\otimes 8}$ and $T^8=I$ on words.
- The $T^2$ sign is $+1$ on fibers that are constant on both cycles and on fibers that alternate on both cycles.
- $\pi^2=(0\,2)(4\,6)(1\,7)(3\,5)$.
- The $\pi$-orbits of the edges $\{0,1\}$ and $\{0,3\}$ form a connected 8-cycle.
- The operation $\Phi$ in §2.3 is the inverse of the $B$-half of a one-step turn. It commutes with all turns, sends port $1\mapsto3$ and fixes port $0$.
- The quartic majorant and the identity $N(N-1)(N-3)(N-4)=(N)_4-2(N)_3+2(N)_2$ hold, together with the cap $7/2560$, which gives $p_w\le 7/10$.
- Parity and evenness of the crossed fiber $k$ in §5, and weight $2$ of an alternating $h$ on any transversal of $\pi^2$.
- $15<70$.

**Randomized check:** 300 random sets of 8 distinct binary words all have at least five projections on some four-set. This only illustrates the §4 argument, which I also verified by hand.

**Block lemma, combinatorial part (exact enumeration):** I listed every connected square support with all degrees $\ge2$, no two rows or columns sharing exactly one position, and excess between 1 and 4, for $n=3,\dots,7$.
- $n=3$: excess 2 and excess 3.
- $n=4$: excess 4 only. There are four classes, with $(R,C)=(2,2),(2,4),(4,2),(4,4)$.
- $n=5,6,7$: none.

**Block lemma, NUMERICAL part:** a unitary-completion search realises every one of these patterns except $(R,C)=(2,2)$. That is exactly the set the lemma allows ($R+C\ge6$, with equality only for $\{2,4\}$). The search did not find a counterexample.

## 3. Step-by-step check

**§1, the fiber identity (1) (proved; accepted).**
- Odd $h$ vanishes because $T^4=D^{\otimes8}$, which I confirmed.
- On the even-weight group, the characters $t$ and $t+\mathbf 1$ coincide. Every nonconstant class has a representative of weight 1 to 4, where $\operatorname{tr}D^t=0$ applies. Fourier inversion then gives $Y_h^{\mathsf T}X_h=1/128$.
- For the one-qubit statement, insert a traceless low-bit operator $\sigma_i$. Replacing $t$ by its complement turns $\sigma_i$ into $D_i\sigma_i$, which is still traceless. So every class has a representative supported on at most four sites, and all Fourier coefficients vanish.

**§2.1–2.2, rank graph (proved; accepted).**
- *Fiber action.* On a fiber constant on cycles, $T$ acts as $(-1)^{h_0+h_1}P_\pi$. So $P_{\pi^2}x=-x$ for $x=X_h$, and also for $x=Y_h$.
- *Excluding a rank-one edge.* A rank-one edge would make $\{i,k\}$ have rank 4 for every other site $k$, which isolates the edge. Correct.
- *Pencil step.* An all-singular 2-plane of $2\times2$ matrices is $u\otimes\mathbb C^2$ or $\mathbb C^2\otimes v$, which drops a one-site rank. I recomputed the double-root normal form: the determinant is $t(sg_{11}+t\det G)$.
- *Growth.* I re-derived both inductive steps. In the distinct-root case the rank is $\operatorname{rk}_k U+\operatorname{rk}_k V$. In the double-root case the rank is at least $2\operatorname{rk}_kV$, then $U_1=cV'$ with $c\ne0$ by the rank at $k$, and a rescaling finishes the step.
- *Excluding the distinct-root case.* The decomposition into two product terms is unique, by the two-site planes, which is a Kruskal-type uniqueness. So $P_{\pi^2}$ fixes each product vector, contradicting $P_{\pi^2}x=-x$.
- *Excluding the double-root case.* The vacuum lines are intrinsic. The vacuum coefficient vanishes because $\lambda\ne1$. The basis-free identity $y^{\mathsf T}(O_i)x=\operatorname{tr}O/2$ gives $1=8\cdot\frac12$, a contradiction. It survives invertible changes of basis paired with inverse-transpose changes on the dual.
- *Conclusion.* The graph is $\pi$-invariant. A component of size greater than 4 would be unique and hence invariant, so it would be all 8 sites. Each component therefore has at most 4 sites, the graph has at most 12 edges, and at least 16 pairs have rank at least 3.

**§2.3, reduction (2) (proved modulo round-1 §3, which was accepted in `review_gpt63astra_r1.md` and `review_claudeopus55_r1.md`; accepted).**
- The entries of $B_J$ are the $3\times3$ minors of the $J$-flattening. So simultaneous vanishing for $J=\{0,1\},\{0,3\}$ puts both $\pi$-orbits in the graph, and these form a connected 8-cycle (exact check). §2 forbids this.
- The covariants are equivariant for the sign-block $U(2)\times U(2)$, which commutes with $T$. So the Nullstellensatz, averaging and kernel argument of round 1 extends to them.
- In the multiplier for $B_J$, bras exceed kets by three. Also $E_+E_-=0$ and $E_+^2=E_+$. Together these give membership in $\mathcal B_J$.
- *Symmetry $\Phi$.*
  - It is a bijection on diagrams.
  - It preserves sewing instances: both endpoints of an identity wire move and are toggled together.
  - It commutes with turns (exact check).
  - It maps S2 instances to $\pm$ S2 instances, by $DE_\varepsilon=\varepsilon E_\varepsilon$ with a parity common to all $\sigma$.
  - It maps $\mathcal B_{\{0,1\}}$ onto $\mathcal B_{\{0,3\}}$, because every toggle there lands on an $E_+$ wire.
- Hence S3 holds if and only if $\mathcal B_{\{0,1\}}\subseteq\mathcal R$. This is a correct **reformulation**, not progress toward a certificate. The document says so: "not proof that the bundled insertion vanishes".

**§3.1, block lemma (proved; accepted).** I re-derived the following.
- The twin-column and disjoint-pair facts.
- The inequalities $2r\le n-c$, $2c\le n-r$, $n-r,n-c\le f$, which give $n\le f+\lfloor f/2\rfloor$.
- The three-row observation.
- Each case $n=6,5,4,3$, including the $\{4,3,3\}$ row-degree case for $n=5$ and the case of one degree-4 column and its twin for $n=4$.
- The cofactor argument that the heavy $2\times2$ block has determinant 0 and mass 1.

The exhaustive enumeration in §2 agrees with this case analysis.

**§3.2 (proved; accepted).**
- The fiber mass is 2 and the mass of each low value is 1. Each low value then needs at least two words, so $b_h\ge0$.
- I checked the counting identity (3): there are 8 even extensions of a high restriction on a four-set.
- With $0<e<8$, all excess lies in one parity block on every cut. It follows that $h+h'$ is constant, so there are at most two exceptional fibers, and if two, they are complementary.
- *Divisibility.* The $T^2$ sign is $+1$ in both cases (exact check). So words fixed by $\pi^2$ vanish, which forces $4\mid b_h$ when $h$ is fixed by $\pi$ and $b_h$ even when $h$ alternates. Hence $e=4$, with either one fiber of 8 words or two complementary fibers of 6 words.

**§4 (proved; accepted).** Heavy-by-heavy entries lie in fiber $h$, whose mass is 2. Two possibilities remain:
- two order-3 components, each with 4 entries;
- an order-4 component with $R+C=6$, where the two heavy lines have degree 4.

Either way there are 8 such entries. So all 8 words of the fiber project to at most 4 heavy rows on every four-set, which the greedy argument rules out.

**§5.1 (proved; accepted).**
- A small word has to lie in $h$ or $\bar h$. Its $\pi$-orbit has size 4, with two words in each fiber.
- On the transversal cut, $\pi^2$ transposes the flattening. Diagonal words are fixed by $\pi^2$ and have $T^2$ sign $+1$, so they vanish.
- *Order-4 case.* The crossed $2\times2$ block contains all four words of the ordinary fiber $k$, of mass 2. These saturate two rows that also carry small entries, a contradiction.
- *Order-3 case.* The heavy support is a 4-cycle. The two small entries in a square are not reversals of each other, so the cross corners lie in fiber $k$ and are not small. The determinant-zero relation then forces $t\ge3/10$, a contradiction.

**§5.2 (proved; accepted).**
- The 3/3 and 2/2 splits hold, and the row-excess count $3+14-16=1$ is right. So there are exactly two heavy rows per exceptional restriction, with complementary low labels.
- The order-3 components are excluded because each would contain a small entry.
- In the order-4 component every entry has mass at most $2/5$. The crossed rectangle cannot hold 4 entries ($8/5<2$). It cannot hold 3, since the fourth word of $k$ would be forced into the missing corner. So it holds exactly 2.
- The same-high rectangle is then full. That gives a pair of words differing exactly on $S$ for each of the 70 four-sets $S$, but six words have only 15 pairs.

**§6.** The combination with the zero-excess exclusion is cited correctly. `../../l3-certified-53689d8c/C3/review_gpt62astra_r2.md` accepts that part as a sound partial result, and the document does not claim to replay it. The support bound uses $Y=\bar X$ and probabilities, so the document rightly says it does not bear on complex points or on S3.

## 4. Hidden hypotheses and scope

I found no hidden hypotheses:
- (R1) uses only the complex equations, with $Y$ independent of $X$.
- (R2) uses only physical AME vectors in $V$, plus the cited, independently reviewed 512 exclusion.

The document does not overstate any result as progress on S3 or C3.

## 5. Status of S3

S3 remains open after this submission. Closing it requires one of two things:
- a finite $\mathbb Q(i)$ certificate, which by §2.3 is equivalent to showing $\mathcal B_{\{0,1\}}\subseteq\mathcal R$;
- a complex point of the system, which would refute S3.

Neither is supplied.

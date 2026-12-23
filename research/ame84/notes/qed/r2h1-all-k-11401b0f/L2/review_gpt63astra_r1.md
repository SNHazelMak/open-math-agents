# Review of `L2/proof_gpt63astra_r1.md`

**Verdict: accept.** The proof is correct as stated and proves exactly lemma L2. It uses no hidden hypotheses beyond a nonempty four-balanced $C$, so $k>0$ and $N=256k$.

## What was checked against the target

* **Statement vs. Lean `def H1`.** I fetched `reductions/OpenQuantumProblem35.ame_8_4_open.R2.lean` and the upstream definitions in `google-deepmind/formal-conjectures`, `FormalConjectures/OpenQuantumProblems/35.lean`.
  * `permuteConfig π x = x ∘ π`.
  * `combineFirst 4` places $a$ on sites $0..3$ and $b$ on sites $4..7$.
  * Therefore `atCut π` is a bijection $\mathrm{Config}\,4\,4\times\mathrm{Config}\,4\,4\to\mathrm{Config}\,8\,4$. Its row sites are $\pi^{-1}\{0,1,2,3\}$, and as $\pi$ ranges over $S_8$, every 4-set and every ordering on each side occurs.
  * So the balance clause is exactly "four-balanced".
  * Condition (1) of the proof is H1's matched-rectangle clause verbatim: one $L$ and $g$; for each $(\pi,a\ne a')$, some $\sigma$ satisfying the membership biconditional; every common column gives $e_x-e_y-e_u+e_v=w_b-w_{\sigma b}\in L$ with $g=1$.
  * Condition (2) matches the lemma: $M=2^{N-24}$, one labelling, and one chosen orientation per cut. The proof shows (1)⇒(2) for both orientations. It shows (2)⇒(1) for any choice of orientation, so both the "for some choice" and "for every choice" readings hold.
* **(1)⇒(2).**
  * Every row of $R$ is supported on $C$ because of the biconditional.
  * Because $g(0)=0\ne1$, we have $\sigma b\ne b$ on common columns. So $x,y,u,v$ are four distinct words, and each row has Euclidean norm 2.
  * $\phi=H\cdot g$ is additive on $\Lambda\subseteq L$.
  * **Kernel.** For each row, the constant function and every function of one site lie in the kernel: a row site cancels between $x,u$ and between $y,v$, and a column site cancels between $x,y$ and between $u,v$.
  * **Dimension 25.**
    * Every letter occurs, with $64k>0$ occurrences, so restriction is injective.
    * Distinct-site inner products equal $16k\cdot(\sum f)(\sum g)=0$, using the two-site count $16k$ obtained from balance on a 4-set containing both sites.
    * Each centred space is orthogonal to the constants.
    * Hence $r\le N-25$.
  * **Hadamard.** We get $2^s\le|D|\le2^r$, so $2^s\mid H=2^{N-25}$.
  * **Adjugate construction.** $Az_J=(H/2^s)q^{-1}D\mathbf1=H\mathbf1$.
  * **Cramer step.** Each $D_i$ is $0$ or $\pm$ an $r$-minor of $R$. By minimality, $2^s\mid D_i$. This gives the integer identity $qv=\sum(D_i/2^s)u_i$. Then $q(\phi(v)-v\cdot z)=0$ with $q$ odd, so $\phi(v)=v\cdot z$.
  * **The $r=0$ case** occurs only when every $B(a,a')$ is empty, and it is trivial.
  * **Bins.** Finally, $\sigma$ restricted to $B$ is a bijection shifting the difference by $H$. So bin $t$ injects into bin $t+H$ and conversely, and the bins are equal.
* **(2)⇒(1).**
  * **Character sum.** $\sum h(t)\zeta^t=\sum_{t<H}(h(t)-h(t+H))\zeta^t$.
  * **Irreducibility.** The proof shows $X^H+1$ is irreducible. Its argument is a self-contained Gauss-lemma-plus-Eisenstein argument, and it is correct: $(X+1)^H+1\equiv X^H \pmod 2$ for $H$ a power of 2, with constant term 2. This is the standard fact that $\Phi_{2^m}(X)=X^{2^{m-1}}+1$; see, for example, Lang, *Algebra*, Ch. IV §3 and Ch. VI §3.
  * **Transpose.** $PP^*=kI$ with $P$ square and $k>0$ gives $P^*P=kI$. Its off-diagonal entries are exactly the reverse-orientation character sums, with the same labels.
  * **Within-side reorderings** only relabel rows and columns. Swapping a row pair maps $h(t)$ to $h(-t)$, which preserves the test because $-H=H$.
  * **Transpositions.** Pairing bin $t$ with bin $t+H$ gives a permutation $\sigma$ that preserves $B$ and fixes the complement, so the biconditional holds. Each rectangle maps to $\mp H=H$ under $f=\langle z,\cdot\rangle$.
  * **The character.** $L=f^{-1}\{0,H\}$ and $g:L\to\{0,H\}\cong\mathbb Z/2$ form a single subgroup and homomorphism for all $\pi$.

## Falsification attempts (no scripts are cited by the proof)

The proof is pure mathematics and cites no scripts, so there was nothing to re-run. I tried to falsify the two non-routine steps at toy scale with exact arithmetic. The script is [`verify_gpt63astra_r1/toy_extension_check.py`](verify_gpt63astra_r1/toy_extension_check.py), and its output is [`toy_extension_check.out`](verify_gpt63astra_r1/toy_extension_check.out).

* **Extension step.** I generated random rectangle-shaped rows that are consistent with some character. For each instance I ran the exact construction: a minimal-2-adic $r$-minor and $z_J=(H/2^s)q^{-1}\mathrm{adj}(A)\mathbf1$ with $H=2^r$. Every row satisfied $\mathrm{row}\cdot z\equiv H\pmod{2H}$ in all 246 instances, including 57 with $s>0$. All instances also satisfied $|D|\le2^r$.
* **Dyadic cancellation.** For $M=2,4,8,16$, I tested 8,000 histograms. Exact reduction modulo $X^{M/2}+1$, a floating-point cross-check and the antipodal test agreed in every case, with 0 mismatches.

These checks are **numerical/toy sanity checks only**. The acceptance rests on the mathematical verification above.

## Minor remarks (not gaps)

* "Orthogonalizing rows … lengths at most two" is Hadamard's inequality. Rows restricted to $J$ have norm at most 2.
* The modulus $M=2^{N-24}$ is far from tight; any $M$ with $2^{r+1}\mid M$ would do. The lemma is only claimed for this $M$, and the reverse direction works for any power of two $M\ge2$.
* The closing sentence correctly disclaims that L2 decides neither the full-support case nor proper supports.

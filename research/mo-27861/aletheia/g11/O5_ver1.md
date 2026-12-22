# O5 — verification report 1 (independent, sceptical)

Target: `O5_gen.md` (hypercentral rigidity; nilpotent covers $T_Q(P)$; cyclic-centre splitting;
corollary "no nonconstant periodic tower has a non-nilpotent member of order ≤ 511").

**Verdict: correct.** Every proof step was checked by hand; all quoted GAP computations were
re-run and reproduce exactly; independent brute-force counter-checks of each lemma found no
counterexample. Only cosmetic/expository issues remain (none affects validity).

## Step-by-step check of the proof

* §1. $U\cap Z_k(X)\le Z_k(U)$ and $H(G/Z)=H(G)/Z$ give $|A/H(A)|\ge|I H(A)/H(A)|=|I/(I\cap H(A))|\ge|I/H(I)|=|G/H(G)|$;
  monotone around a cycle ⇒ equalities ⇒ $A=IH(A)$, $I\cap H(A)=H(I)$. Triviality of $H(A)$ on $K$
  ($[\alpha,c_x]\in I\cap H(A)=H(I)$ ⇒ $\alpha(x)x^{-1}\in H(G)$) and kernel $=H(A)$ (centreless $K$) are correct.
  $D(A)=D(I)$: "nilpotent modulo a hypercentral normal subgroup ⇒ nilpotent" is correct
  ($X/Z_\infty(X)$ is a centreless nilpotent quotient, hence trivial). $|D(A)|=|D(G)|/|D(G)\cap Z(G)|$,
  monotone ⇒ $D\cap Z=1$ ⇒ $D\cap H=1$. ✔
* §2. Fibre-product embedding (order count $|K||P|/|Q|=|G|$) ✔; description of $A$ as compatible pairs ✔
  (uses §1 that the $K$-part is inner, and every $k$ occurs via $\beta=c_x$); $D(A)\leftrightarrow D(K)\times1$ ✔;
  $A/D(A)\cong T_Q(P)$ ✔; central lift of $Z(Q)$ by $q\mapsto(q,1)$ ✔; $Z(G)\cong Z(P)\cap N$ ✔.
* §3. Componentwise decomposition of $T$ ✔. Lemma "$T$ nilpotent, $Q\ne1$ ⇒ $T$ a $p$-group": $p'$-element
  $\beta\in R$ centralises $\Delta(P)$ ⇒ $f(x)=x^{-1}\beta(x)$ is a homomorphism into $C$; shears $\tau_u$,
  $\beta\tau_u\beta^{-1}=\tau_{\beta u}$, so $\beta$ fixes $\Omega_1(C)$; then $\beta^t(x)=xf(x)^t$ ⇒ $\beta=1$. ✔
  $Q_p=1$: cited fact (nilpotent Aut of noncyclic $p$-group is a $p$-group) — checked computationally (below);
  noncyclicity of Aut (non-commuting opposite shears; I verified $\psi\varphi(e_1)\ne0=\varphi\psi(e_1)$) ✔.
  Largest-prime argument for cyclic components: correct, using that a prime is either noncyclic at
  every level or at none (see finding 3). ✔
* §4. Rank bound (2): $R$ a $p$-group fixes $z\in\Omega_1(C)\setminus1$; shears into $\langle z\rangle$ commute
  with $R$ and with $\Delta(P)$ (since $u$ kills commutators), so lie in $Z(T)\cap R$ ✔. Directness criteria
  ($Q$ abelian; $N\le Z(P)$; $P=Q\times N$ with $R\cong\operatorname{Hom}(Q,Z(N))\rtimes\operatorname{Aut}N$ and
  the centralising section) — all verified by direct computation of compositions ✔. Nondirect ⇒ $Q$ nonabelian,
  $C<N$, $d\ge2$, $|N|\ge p^{d+1}\ge p^3$ ✔. Cyclic centre ⇒ $d=1$ ⇒ direct ✔.
* §5. $B=\operatorname{Aut}N$ is a quotient of the $p$-group $Y$ ✔; odd $p$: $(m,b)\mapsto(m^{-1},b)$ is an
  automorphism of $M\rtimes B$ of order 2, contradicting that $\operatorname{Aut}Y$ is a $p$-group one step later ✔.
  (4) $Z(Y)=M^B\times W$ (images of $\operatorname{Hom}(Q,Z)$ cover exactly $Z[m]$; $\alpha\in W$ acts trivially on $M$
  so the product is direct) ✔. $\exp W\le\exp Z$: binomial formula and $v_p\binom{p^b}{j}\ge b-v_p(j)\ge b-j+1$ ✔.
  Alternative $\exp Z\le m$: $|M|\ge|Z|$ ⇒ $|N_{i+1}|\ge|N_i||\mathrm{Out}N_i|$ ⇒ Out trivial ⇒ (Gaschütz) $N=C_2$,
  then $2^d=2$ ⇒ $Q$ cyclic ✔. Alternative $\exp Z>m$: $\exp W=\exp Z$, $M^B\ne1$ ⇒ $Z(Y)$ noncyclic ✔.
* §6 and corollary: $G_i\cong K\times H_i$, $K$ complete (extension by identity) ✔; cyclic-centre splitting
  $K\times E\times Y_j$ ✔; order arithmetic ($|K|\ge6$, $|H|\le85$; nondirect ⇒ $|G|\ge p^6$ or $|K|\le63$;
  twisted alternative needs $|N|\ge128>85$; independent odd factor $\le85$; independent 2-factor ⇒ $|K|\le127$,
  $Q_2=1$ ⇔ odd $K^{ab}$) ✔. The argument indeed uses data of the single member only.

## Computations

Re-runs (byte-identical results): `O5v_rerun_bounds.out` = `O5_check_bounds.out`
([1267,95,38], no nonabelian 2-part, 14 odd-abelianisation centreless groups, none complete, 21 odd
noncyclic $p$-groups, none with $p$-group Aut); `O5v_rerun_twist.out` = `O5_check_twist.out`
([340,57,73], eight cases $\exp W>m$, none $\exp W\ge\exp Z$). The two big census runs
(`O5_check.out`, `O5_check_cyclic.out`) were not re-run (not used in the proof); their totals were
checked for internal consistency (1037+22823+39+682+3784+7+65=28437, leaving 4538;
524+4575+289+675+191+9=6263), and the nine survivors coincide with the nine non-nilpotent fixed
points with nontrivial centre that I extracted independently from the census `search/out/ag_*.txt`
(the tenth census fixed point is $D_8=(8,3)$).

Independent counter-checks (new scripts, library `O5v_lib.g` builds $T_Q(P)$ explicitly as a fibre product):

1. `O5v_misc.g` → `O5v_misc.out`:
   * cited fact of §3 (Helleloid): all noncyclic $p$-groups of orders 4–64, 9–243, 25–625, 49, 343:
     255 have nilpotent Aut, every one a $p$-group. ✔
   * bounds, recomputed differently (all centreless groups ≤127 incl. prime powers; completeness by $|\mathrm{Aut}K|=|K|$):
     complete groups ≤127 are (6,1),(20,3),(24,12),(42,1),(54,6),(110,1),(120,34),(120,36), all with even
     abelianisation; no centreless $K\le63$ with nonabelian Sylow 2 in $K/\gamma_\infty K$. ✔
   * twist, recomputed with $W$ as a subgroup and $m$ looping over all powers of two below $\exp Z$:
     199 eligible 2-groups ≤64, 73 pairs, never $\exp W\ge\exp Z$. ✔
2. `O5v_lemmas.g` → `O5v_lemmas.out`: every $p$-group $P$ of order 4,8,16,32,9,27,25 and every normal
   $N<P$: whenever $T_{P/N}(P)$ is nilpotent (1431 cases, incl. 55 with $Q$ nonabelian and $N\not\le Z(P)$)
   it is a $p$-group (§3); in all 1376 cases with $Q$ abelian or $N$ central, $T\cong Q\times R$ (§4); in all
   1350 cases with $N\ne1$, $\operatorname{rk}\Omega_1(Z(T)\cap R)\ge d(Q)$ (2). 0 failures. (626 non-nilpotent $T$
   occur, as expected — the lemmas need nilpotency.)
3. `O5v_exp.g` → `O5v_exp.out`: $P=Q\times N$ for 8 small $Q$ and all $N$ of order ≤16 (2-groups) or ≤27
   (3-groups), 148 pairs: $\exp Z(R)\le\exp Z(N)$ always (§5). ✔
4. `O5v_formula110.g` → `O5v_formula110.out`: all non-nilpotent groups of order ≤110: the §1 inequality
   $|A/H(A)|\ge|G/H(G)|$ never fails; in the 222 equality cases (212 with $D\cap H=1$) $A=IH(A)$,
   $|D(A)|=|D(G)|$, $D(A)\le I$, $|I\cap H(A)|=|H(G)|/|Z(G)|$ all hold; formula (1)
   $A/D(A)\cong T_Q(P)$ with $|R|=|H(A)|$ holds (IdGroup equality) in all 206 cases with $H\ne1$. ✔
   The same test to order 200 (`O5v_formula.g` → `O5v_formula.out`, completed): no inequality failure;
   1444 equality cases, 1394 with $D\cap H=1$, no §1 failure; formula (1) verified in all 1382 cases with $H\ne1$. ✔

## Findings

1. **(cosmetic)** §3 cites Helleloid's survey Thm 5.1 for "noncyclic $p$-group with nilpotent Aut has $p$-group
   Aut". I could not read the PDF to confirm the theorem number; the statement is the one already used in
   verified O2 and passed the 255-group check above. Give the precise statement in the text.
2. **(cosmetic)** §6, minimum-order assertion: to conclude $\operatorname{Aut}^n(Y_0)\cong Y_0$ from
   $K\times E\times Y_n\cong K\times E\times Y_0$ one needs cancellation (Krull–Schmidt, or: $Y_j$ is the product of
   the Sylow subgroups of $H(G_j)$ for primes not dividing $|Q|$). Not stated; trivial to add.
3. **(cosmetic)** §3 largest-prime argument: state explicitly that each prime outside $|Q|$ is noncyclic at all
   levels or at none (noncyclic $\operatorname{Aut}P_r$ is an $r$-group direct factor of the next cover), so a cyclic
   component at a prime $r>q$ would contradict maximality of $q$. The text implies this but compresses it.
4. **(cosmetic)** "Statements about covers are invariant under change of coordinates on the base": the cycle
   isomorphism $G_n\cong G_0$ identifies $(P_n\to Q)$ with $(P_0\to Q)$ only up to an automorphism of $Q$. All
   properties used (directness, $Q$ abelian, $C<N$, ranks, exponents, orders) are invariant, so this is fine.
5. **(cosmetic)** "One cyclic centre" includes the trivial centre; then $E=Y=1$ and the tower is constant ($K$
   complete), consistent with O1(D). Worth a sentence.
6. **(cosmetic)** In the census summary, "28,437 with nontrivial centre" and the subsequent counts refer to
   non-nilpotent groups of non-prime-power order (prime powers are skipped as nilpotent); counts verified as stated.

No fatal, serious or fixable issues found. Novelty: refines verified O1 (Fitting → hypercentre, exact cover
iteration, cyclic-centre splitting, new ≤511 one-member corollary); not in the background list.

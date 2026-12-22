# C1 independent verification

**Verdict: fixable.** The construction and converse are valid. The recorded
searches support both exclusions. The draft overstates one GAP check, leaves
the results blank, and should distinguish more possible transitions from more
solutions. I found no counterexample to the reduction.

## Numbered findings

1. **Serious — unfinished computational evidence (C1_gen.md:169,245,252–254,270,274).**
   `RESULTS_CHECK1`, `RESULTS_SEARCH` and `RESULTS_RELEVANCE` are placeholders.
   The recorded product isomorphisms for $N=15$ stop after $(12,2)$: there
   are six, **not seven**. `C1_check1_log.txt` reports a timeout and
   `C1_check1b_log.txt` a memory failure at the first resumed product,
   $(16,3)$. Do not claim that GAP confirmed that case. `C1_check1c_out.txt`
   has three successful $N=35$ examples. The failed example is not an
   assumption in the proof. The surviving search logs are a different matter:
   all workers have final markers. The current B drivers read `C1_search3.g`,
   including Lemma 9; `C1_search2.g` is not the final driver. The analyzer
   writes a file only if given the output filename argument.

2. **Fixable — B logs contain extra records.** There are 1,415 `P` lines,
   but the final `D` counters sum to 1,399. The differences are precisely
   `SmallGroup(32,i)` for $i=10,11,12,29$ with respectively 2, 11, 2, 1
   extra `P` rows; the four final counts are zero. All 16 are the old
   seven-field format, have $|\operatorname{Aut}L|>32$, and give no
   candidate. This is consistent with an append/restart using stricter
   filters. Do not present 1,415 as a homogeneous post-filter count. The
   original analyzer does not verify this consistency or reject missing
   IDs; the independent audit checks source identities, not just counts.

3. **Fixable — scope of (iii), lines 46–50.** Compatibility is equivalent to
   the existence of a **single** effective twist $T^*$ at every step, by
   Lemmas 1–2. There are more candidate arrows than for plain Aut (e.g.
   $F_{C_2}(C_4)\cong C_2^2$ rather than $C_2$), not proved strictly more
   solutions. Coprime exponents make (C) vacuous, not (R). At the level of
   local data take $e_K=2,e_L=3,B=C_2,A=C_3^2$: the glued group is
   $C_3\times C_6$, failing (R). This is not a cycle counterexample.
   Indeed the coprime case cannot occur on a cycle, as shown below.

4. **Fixable — Lemma 4, line 133.** As a standalone lemma for arbitrary $M$,
   require every new prime to exceed $\max(M,E,3,p_{j-1})$ (omit the last
   argument initially). Otherwise $p_i>E$ and invertibility of the residue
   $2\bmod p_i$ have not been ensured. The theorem already uses this larger
   bound. For $s=0$ state explicitly that $N=1$ and $H=1$.

5. **Cosmetic — Lemmas 1 and 3.** The canonical map from the quotient Hom
   group is precomposition with the quotient, not restriction. For $H'=C$
   use $2x2^{-1}x^{-1}=x$ with $2$ denoting the doubling automorphism,
   to avoid the convention-dependent expression $[x,2]=x$.

## Proof audit

* **1–2.** A central-valued map from $T$ annihilates $eT$; the induced
  isomorphism commutes with postcomposition, so it identifies the actions,
  not merely their orders. Each cyclic factor contributes its torsion
  subgroup and hence the stated gcd product. At prime $r$, reduction at
  maximal valuation followed by reduction to any smaller valuation equals
  the latter reduction. Pairwise compatibility at the gcd supplies exactly
  that smaller reduction. Conversely reducing a glued twist gives (C).
  This includes absent primary parts and $e=1$.
* **3–4.** Faithfulness gives $C_H(C)=C$ and doubling has no nonidentity
  fixed point. The normal Hall subgroup is unique and characteristic.
  Complement conjugacy applies with abelian kernel; correcting the restriction
  on $C$ by a unit then fixes the complement pointwise by faithfulness.
  Doubling gives $C=H'$. Any normal subgroup disjoint from $C$ centralizes
  it and is trivial. In the CRT argument a prime dividing $t_j$ causes
  no unit obstruction, and for a prime not dividing $t_j$ the two forbidden
  residues are avoidable exactly as stated. With finding 4, Dirichlet applies;
  increasing order handles the reverse nondivisibility. The truncated
  abelianisation follows by CRT.
* **5–6.** The formula can be checked without relying on the precise BCM
  citation. For $\phi\in\operatorname{Aut}(H\times K)$ let $U,V$ be the
  projections onto $H$ of $\phi(H),\phi(K)$. They commute and generate $H$,
  so their intersection is central, and $H=U\times V$. Moreover $V\times1$
  centralizes $\phi(H)$ and hence lies in $\phi(K)$ because $Z(H)=1$.
  Thus $\phi(K)=(V\times1)\times(\phi(K)\cap(1\times K))$, forcing $V=1$
  by the no-common-factor hypothesis. Consequently $\phi(K)=K$, and the
  induced map on $H$ and restriction to $K$ are automorphisms. Commutation
  forces the remaining entry into $Z(K)$, and all such triangular maps
  are invertible. Composition is as written; inner automorphisms act
  trivially on the abelianisation. Krull–Schmidt cancellation applies
  by finiteness.
* **(i)–(iii).** Every nontrivial direct factor of the chosen holomorph
  contains a prime in its order larger than every $|K_i|$. This verifies
  the no-common-factor hypothesis at **each** step. Induction and cancellation
  preserve the return and the strict first step. For trivial effective twists
  use $H=1$. The converse is immediate and gives no independent evidence
  of existence. In the two-step notation the first twist is $B$, the next $A$.
* **7–9 and (iv).** A centreless source has centreless successor and
  nondecreasing order, hence equality throughout a closed walk would force
  inner automorphisms only. The two order identities follow from the split
  product. Central maps killing $L'Z(L)$ give automorphisms by the displayed
  kernel test; their intersection with the inner group is in fact exactly
  $Z_2(L)/Z(L)$. For Lemma 9, commuting with the complement gives both
  required restrictions; commuting with translations would additionally
  require trivial action on them, so using only the upper bound is safe.
  All order and divisibility screens are necessary, and `IdGroup` in B is
  needed only in the small return order. The conclusion for a general
  complete $H$ uses Lemma 5 and cancellation with fixed twist $H^{ab}$;
  (R) need not hold for that twist, so the unrestricted searches matter.

## Extra counter-check: maximum prime in the centre

For any $K$ with nontrivial centre let $p$ be the largest prime dividing
$|Z(K)|$. Every prime dividing $|Z(F_T(K))|$ is at most $p$. By Lemma 9's
subgroup inclusion it suffices to treat $Z(\operatorname{Aut}K)$. Suppose
$\alpha$ there has prime order $r>p$. As it commutes with all inner
automorphisms, $f(x)=x^{-1}\alpha(x)$ is a homomorphism into $Z(K)$.
Set $D=f(K)\ne1$. The norm $\prod_{j=0}^{r-1}\alpha^j(d)$ is $1$ on $D$
by telescoping. Thus $C_D(\alpha)=1$ by coprimality. The restriction of
$f$ to $D$ is bijective, whence $K=\ker(f)\times D$. Every automorphism of
$D$ extends by identity, so $\alpha|_D$ is central in $\operatorname{Aut}D$.
Take a nontrivial Sylow $q$-subgroup $P$ of $D$ of exponent $q^a$.
On $P^{q^{a-1}}\ne1$ the induced automorphism group contains the full
general linear group: lift invertible matrices on the cyclic summands of
largest order and fix the others. Thus $\alpha$ acts there by a scalar, of
order dividing both $q-1$ and $r$, necessarily the identity. This contradicts
$C_D(\alpha)=1$. The maximal centre prime is therefore constant around
any twisted cycle. This also rules out the coprime-centre scenario in (iii).

## Independent computations

`C1v_audit.py` checks the 92,804 distinct input IDs against every `nr_`
count, rebuilds both source sets including cyclic IDs, and checks the
generator's output. In A there are 2,044 sources and 4,353 edges (2,309
nonempty twists); all 1,534 noncyclic untwisted images match the Aut
census. Another 682 distinct nonempty twists match independent $F_m$
data. After deleting loops, Python's topological sort succeeds on all
2,613 vertices, independently of Tarjan. The ten plain loops and two
nonempty loops (both twist $C_2$, at $(2,1)$ and $(336,210)$) are harmless.
The maximum centre prime never increases on these edges and drops on 2,762,
counting the trivial centre as 1.

In B the 2,869 sources report 9,134 twist classes. Of the 1,415 recorded
partner checks, 321 have $512\le |L|\le2000$ and **none** has
$|\operatorname{Aut}L|\mid |K|$. The other 1,094 contain 38 divisibility
passes and seven actual returns, all fixed points. Part A independently
excludes a nonconstant return in this lower range.

**GAP rerun, not just reanalysis.** `C1v_check.g` under GAP 4.16.1
recomputed the centres of all 3,768 distinct A/B sources (`C1v_centres.out`).
Using those primary decompositions, `C1v_audit.py` enumerated effective
twists independently by appending cyclic prime-power summands with cost
$\prod_j\gcd(d,b_j)$ for centre summands $C_{b_j}$. Every A twist and
weight agreed; every B source's total and each logged partner size agreed.
This checks the B enumeration, not every unlogged filter decision.

I additionally ran a brute-force two-step search for **all** $|K|\le32$,
$|L|\le2000$, directly iterating SmallGroups, not the candidate lists.
The search uses g10's `TwClasses` with the independent count check above;
it constructs each group by a different faithful action: the automorphisms
act on $K$ and on disjoint torsion blocks, with regular translations in
each block. There were 125 eligible sources, 1,142 constructed partners,
651 comparisons of IDs with `TwFMap` for outputs of order at most 511
(no differences), 403 partner automorphism computations, 10 candidate
reverse maps and only the fixed points $(2,1),(8,3),(12,4)$. Lemma 9
held throughout; Lemma 8 was checked against computed automorphism orders
and excluded all candidates reaching its test at the four discrepant IDs.
The first two stages ended at `CENTRES 3768` and `small n=32` respectively.

The same run checked completeness and abelianisation at $N=3,5,7,11,13,15$
and seven product isomorphisms (four at 3, three at 15). It reached the
900-second limit during the subsequent $N=15$, $(8,3)$ product test.
I do **not** count that or later GAP tests as passed. The Python audit
separately verified eight prime-list examples including the empty case,
and all 128 compatible inputs among 44,017 small primary gluing tests.
To reproduce, run `C1v_check.g` from g11 under the bounded GAP wrapper
with output `C1v_centres.out`, then `py -B C1v_audit.py` (`C1v_audit.out`).
For just the centre and brute-force stages omit the final `CheckHol();`.
The full-radius claims remain computational, conditional on GAP, SmallGroups
and the original census; neither the equivalence nor the searches settle MO 27861.

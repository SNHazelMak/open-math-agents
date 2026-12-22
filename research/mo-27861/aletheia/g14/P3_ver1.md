# P3 — verifier report 1 (independent, sceptical)

Target: `P3_gen.md` (a lower bound at the minimum of a periodic $p$-group Aut-orbit:
$|G|\ge2^9$ for $p=2$, $\ge p^8$ for odd $p$, $\ge p^{11}$ if a centre is elementary;
the centre exponent is constant, and $\exp(Z\cap\Phi)=p^e\le\exp(G/G')$).
Dependencies read: `../g12/P1_gen.md` and `../g13/P2_gen.md`, both verified in earlier rounds.

## Verdict: **correct** (with cosmetic/fixable presentation points)

I checked every step. The argument is valid, given the cited literature (Webb/Gaschütz
centre-fixing, Davitt, Ban–Zhang–Yu, Adney–Yen, Müller/Singh–Garg) and, for $p=2$, the
exhaustive order census of 2-groups through 256 that is part of the background. None of my
own counter-checks found a failure.

## Findings

1. **(cosmetic, withdrawn suspicion) §2 Davitt step.** At first I thought "By Davitt this
   forces $|A|>|P|$" overstated Davitt, which only gives divisibility. It is in fact correct.
   - The displayed bound gives $|A|\ge|\operatorname{Aut}H|\,2^{a+2}$, and Davitt gives
     $|\operatorname{Aut}H|\ge|H|$. Together, $|A|\ge|H|2^{a+2}>|H|2^a=|P|$.
   - This contradicts $|A|\le|P|$ on the chosen edge.
   - Suggest writing the one-line chain out.

2. **(cosmetic) §3, constant cyclic case: class three at every member.** The fact used
   needs $c=3$ at each member, whereas P2 only gives class $\ge3$ at the extremal $P$.
   It holds automatically: there $m=4$ and $v=2$, so $|P:Z_2|=p^2$ and $P/Z_2$ is abelian,
   giving $c\le3$; and $c=2$ would mean $v=0$. Worth stating.

3. **(cosmetic) §4c, $[b_0,y]^p=[b_0,y^p]=1$.** Correct but terse.
   - For $b_0\in Z_2(P)$ the map $g\mapsto[b_0,g]$ is a homomorphism $P\to Z$. So
     $[b_0,y]^p=[b_0,y^p]$.
   - That homomorphism kills $P'\supseteq\gamma_3\ni y^p$, which gives $=1$.
   - Add this sentence.

4. **(fixable / dependency) The $p=2$ bound rests on the census.** "No shrink, and no
   equal order with an equal non-elementary centre exponent, through 256" is taken from
   `search/out/ag_*.txt`.
   - I re-parsed the census independently: 58,760 rows (8 `cyc`, 58,585 `big`, 167 `ok`).
   - Every `big` row has recorded $|\operatorname{Aut}|\ge2|P|$; the minimum ratio is 2,
     at (256,321).
   - Among the `ok` rows, the noncyclic 2-groups with 2-power $|\operatorname{Aut}|\le|P|$
     are exactly the 17 equal-order groups
     ((8,2), (8,3), …, (256,502), (256,537), (256,538)), with no strict drop. This matches
     `P3_check.out`.
   - P3_check tests (1) at every equality case; none has equal non-elementary exponents.
     Accepted, since the census is background.

5. **(fixable / dependency) Literature used without proof.**
   - Webb's centre-fixing Gaschütz: $o\ge1$, and $o=1$ implies $T=X$.
   - Davitt: $m\le4$ implies $|P|$ divides $|A|$.
   - Ban–Zhang–Yu: cyclic centre and $m=5$, odd $p$.
   - Müller's theorem (Singh–Garg 2022).
   - These are standard published results and I believe them correctly quoted. Ban–Zhang–Yu
     is the least widely known: I spot-checked it independently at $5^6$ (finding 9), and the
     generator checked it at $3^6$, $3^7$.

6. **(no issue) §1.**
   - $Z(A)$ fixes $V$ and $\Omega_1Z$, and $\alpha^{p^l}=1$ by binomial expansion. Hence (1),
     $\exp Z(A)\le\min(\exp(Z\cap F),\exp U)$, and constancy of $p^e$ around the cycle.
   - No abelian member.
   - The elementary case: $u+o\ge rd$, $q\ge rd+5$; the $q\le10$ analysis forcing $A=I\times C_p$
     at odd $p$; $h_Z=1$ at $p=2$.
   - The **Observation** (two-generator nonabelian 2-group with $|L:L^2[L,Q]|=2$ has cyclic
     centre) is correct; it is checked exhaustively in finding 9.

7. **(no issue) §2–§4.**
   - The Adney–Yen bound (2), and $T=X$ with truncated $U/W$ agreement when $o=1$.
   - The odd $(b,1)$ metacyclic facts and the $C_p^3$ quotient contradiction ($p^{b+3}=|P|$
     explicit automorphisms).
   - The noncyclic case.
   - 4a marking counts: I recomputed the three type factors; the minimum at $p=3$ is
     $\approx0.178$, and $9\times0.178>1$.
   - The 4b shift count.
   - 4c: $\gamma_3^p\le\gamma_5$, $\gamma_4^p=1$, $u=2$, $c=5$, rank $\ge2$, and $p^5$ maps
     against $p^3$ per inner coset.
   - All verified line by line.

8. **(no issue) §5, inequality (3) and filters.**
   - (3) follows from Hopf's formula, relation maps and the twisting orbit
     $|Z|^{\mathrm{rank}L}/|\operatorname{Hom}(W,Z)|$. It uses $X\cong\operatorname{Hom}(W,Z)$,
     which holds for every $P$, not only cycle members.
   - Each filter is justified by (1), (2), P2 or Davitt.
   - Independently I tested (3) itself on real groups (finding 9) and re-ran the search with
     the less obvious filters removed (finding 10).

9. **Independent GAP counter-checks (all pass).** Scripts `P3_ver1_*.g`, transcripts `.out`.
   - `P3_ver1_ineq`: (1) and the action of $Z(\operatorname{Aut}P)$ (trivial on $P/\Phi$ and
     on $\Omega_1Z$).
     - Covers every noncyclic $P$ with $p$-group Aut: 2-groups $\le64$ and 3-groups $\le729$.
     - Also covers the 29 census groups of order 128/256 with 2-power $|\operatorname{Aut}|\le2|P|$.
     - 314 groups tested, 0 failures; 9 had $\exp Z(A)=\exp Z>p$.
   - `P3_ver1_obs`: the Observation over **all** 2-generator 2-groups of order 8–256
     (3+8+19+53+162+540 groups). The hypothesis holds for 3 groups at order 8 and 5 at each larger order.
     - The only centre-noncyclic ones are the abelian $C_{2^k}\times C_2$, which the
       Observation excludes by "nonabelian".
     - All nonabelian ones have cyclic centre.
   - `P3_ver1_odd`: the odd-prime $(b,1)$ fact over all 2-generator groups with $U$ of type
     $(b,1)$: 3-groups $\le3^6$ (117), 5-groups $\le5^5$ (42), 7-groups $\le7^4$ (9).
     - Covers all lifts $y$ with $y^p\in P'\setminus\gamma_3$: 264, 940 and 798 pairs.
     - In every case $P'=\langle y^p\rangle$, $b\ge k-1$, and
       $Z=\langle x^{p^{k-1}},y^{p^{k-1}}\rangle$.
     - When $|Z|>p$: $b\ge k$, and $x\mapsto xy$, $y\mapsto y$ is an automorphism.
     - The generator's own lemma check had **no** inputs in this metacyclic branch, so this
       fills a gap in its testing.
   - `P3_ver1_odd` also checks Ban–Zhang–Yu at order $5^6$: all 119 groups with $|Z|=5$ have
     $5|G|$ or $2|G|$ dividing $|\operatorname{Aut}G|$, and no 5-group Aut of order $\le|G|$.
   - `P3_ver1_ineq3`: a direct test of inequality (3),
     $|\operatorname{Aut}I||\operatorname{Aut}Z|\le|\operatorname{Aut}P|\,R$, on actual groups
     $P$. All 68 nonabelian 2-groups of orders 8, 16 and 32 pass with 0 failures. The run was
     killed by the 900 s limit during order 64 (it enumerates good maps with a cap of 4096),
     so this check is partial.
   - `P3_ver1_screen` (unchanged copy of `P3_screen.g`): reproduced `SCREEN PASS`.

10. **Robustness of the §5 search.** `P3_ver1_cover.g` drops the multiplier-exponent filter,
    the $Z(I)$-fit filter, $\exp W\ge4$, $b_1\le e$ and the $m=7$ condition. It also widens the
    $Z$ list (adding $C_{64}$, $C_{16}\times C_2$, $C_8\times C_4$, $C_4\times C_2^2$) and
    $m$ to 4..7, and bounds $t$ only by $\log|\operatorname{Hom}(W,Z)|$.
    - $m=4$: 3 survivors (excluded by Davitt anyway).
    - $m=5$: 4 survivors.
    - $m=6$: 5 survivors.
    - The run hit the 900 s limit inside $m=7$.
    - Every $m\in\{5,6\}$ survivor is killed by the bound $t\ge\log|\operatorname{Hom}(U',Z)|$,
      where $U'$ is $W$ with its top factor raised to $\exp Z$. This bound is justified by (1)
      and by $U\twoheadrightarrow W$, and it gives $v+t\ge9$. For example, (32,2) with
      $C_8\times C_2$ is the paper's residual case, with $t\ge7$.
    - `P3_ver1_cover2.g` reruns $m=5..7$ with only this justified $U'$ bound added; it still
      omits the multiplier-exponent and $Z(I)$-fit filters. It completed. Size filters pass
      27, 164 and 894 pairs at $m=5,6,7$; the raw cardinality test passes 6, 23 and 50 of them.
      **0 survivors** of (3).
    - So the computational premise does not depend on the subtler filters.

11. **Does the screen test the claim?** Partially, and meaningfully.
    - It reruns the **entire** §5 search, the real computational premise at $p=2$.
    - Its direct tests of (1), the central-count divisibility, no small drop, pairing and
      outer order $p$ are exhaustive only through $3^6$ and $2^6$. Orders 128 and 256 are
      sampled (every 139th index plus the six equal-order IDs).
    - At odd primes it checks only the numerical marking inequality for $p\le31$. The odd-prime
      proof (§3–§4) is theoretical and the screen does not test it.
    - The "no shrink through 256" premise comes from the census, not the screen.
    - So `SCREEN PASS` is consistent with the claim but is not by itself a proof check. My
      extra checks (findings 9–10) cover the main untested lemmas.

## Summary

No mathematical error found. The three textual gaps (findings 1–3) are one-line
clarifications. The $p=2$ statement depends on the 2-group census through 256 and on (3)
with Schur covers; both independently re-verified. The odd-prime statement depends on four
published theorems.

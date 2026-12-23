# B-construct, round 4 – independent referee

**Overall verdict: accept** (best new result, not blanket approval). C2, Theorem K proper, C4 and C8 are valid partial results. There is no resolution of the conjecture. The main corrections concern C3's extra local claims, C5's residual characterization and C10's scope. Two independent scripts accompany this review. In particular they produce another unordered nonunit and a missing ordered rational connector.

## Proof audit

I use the report's notation. NB6 is invoked only for $L\ge2$ and $\eta\in\mathbb Z[\omega]$; neither norm one alone nor integrality of the radicand is known to imply this membership. Nothing below assumes the conjecture.

* **C1 — trivial_or_known.** This is a useful change of coordinates in r01 B-chain C1(b–d). Indeed $1+1/x_1$ has trace zero iff $N(2x_1+1)=1$ after multiplying by $N(x_1)\ne0$. The map has nonzero determinant and $S$ is irrational since $(q+1)^2<q(q+4)<(q+2)^2$. Comparing coefficients gives both fractions, also at $L=1$ where $de=0,be=1$. The numerator criterion is the reduced denominator of $al\,t\,c/(qK)$ there. Squarefreeness and $1\le a\le b_1<x_1$ justify the integrality and floor steps. The formula with $j$ presupposes an actual radicand. One `e1_check.py` assertion ends in `if False else True` and is vacuous; its separate check on $j$ is live.
* **C2 — accept.** The product relations and unfactored denominator are equivalent to NB6 and r03 C-nonunit C3. The all-parity factorization is useful. Take the **positive** root $s>1$; for odd $n$ the indicated geometric quotients are symmetric sums of even powers (alternating signs for the plus quotient), hence integer polynomials in $s^2+s^{-2}=q+2$. The analogous even case, signs and all four table entries check. `e4_thmK.py 30` reproduced the symbolic checks through 12.
* **C3 — Theorem K accepted separately from its remark.** For odd $p\mid q+4$, $p\nmid q$ and $v_p(c)=\lfloor v_p(q+4)/2\rfloor$. In the two equal-parity cases C2 makes respectively $U,(q+4)V+U$ and $V,(q+4)U+qV$ units mod $p$, giving exactly the asserted valuation even when $p\mid P'$. The $n=1$ external-prime consequence was in r03 B-distinguished C6; the generalization is new. `e11_Kexact.py` reproduced 5,860 words and 10,801 pairs. For the remark distinguish the always-correct valuation of a quotient from statements about where the primes actually occur.
* **C4 — accept.** The determinant identity gives the two norms on multiplying by $a^2,k$ respectively; $z_1'=-z_1$ holds by (i). Both $X,Y$ factorizations use $N(\omega)=-q$, $N(1+\omega)=1$. The four sign and $q,q+4$ placements are correct. The bracket cannot vanish since $k/a^2$ is nonsquare. In case D, $be^2\mid j^2uP'^2U^2$ implies $be\mid jP'U$ since $v_p(u)\le1$. These extend the $n=1$ divisibilities of NB6.
* **C6 — trivial_or_known.** Direct finite extension of NB12. Monotonicity bounds $a$; $a=2$ forces $64/9<k<9$, hence $k=8$. The three possibilities are all good by the upstream criterion. The separate $b_1=3$ list is correct.
* **C8 — accept.** Assume the fixed prefix is positive and ordered. Matrix multiplication and the NB6 branch equalities give both formulas and the converse. Cancel the common numerator only for $r>0$. The $n=2$ case is r03 C-nonunit C4. For $n\ge3$, $A_n(q)\ge q^{n-1}$ by $A_{m+1}=A_m+qB_m,\ B_{m+1}=A_m+(q+1)B_m,\ B_1=1$; monotonicity justifies the finite scan. For $n=1$ the displayed formula still requires the other integrality and order tests.

## Corrections and checks

**C3 — minor overall; the following two assertions in the remark are wrong.** For opposite parity the *support* statement does follow: substituting $4be\,ga=P'F_-$ into C2 gives, at any odd prime,

$$v_p(\lambda/c)=v_p(ga\,de)-v_p(P')-v_p(c)-v_p(Z),$$

where $Z=U(U+V)$ for even $L$, odd $n$, and $Z=V(U+qV)$ for odd $L$, even $n$. Thus away from $2P'$ only primes in $ga$ or $de$ can contribute. But in the latter parity, if $p\mid (q+4)V+U$ and $p\mid de$, the contribution exponent is $\max(0,v_p(de)-v_p(c))$, not necessarily $v_p(de)$. Indeed $p\nmid V$ by the Pell identity, and $p\nmid U+qV$ since the two factors differ by $4V$. The term $v_p(c)$ cannot be discarded.

* **Exact counterexample to the exponent:** $(11,16,16,68,720;729)$ has $P'=191488$, $T=(237168,233920;218416,215424)$, $E/P'=533629=q^2+3q+1$, $\theta/P'=731=q+2$, hence $n=2$. Take $p=3\nmid P'$. It divides $(q+4)V+U=1464$ and $v_3(de)=2$, but $c=27$ and $\lambda/c=374/15$, so $3\nmid n_0$.
* **Exact counterexample to the empirical allocation:** $(1,2,6,9,30;32)$ from C5 has $P'=108$, $T=(336,306;198,180)$, $E/P'=1121$, $\theta/P'=34$, so again $n=2$. Here $p=5$ divides $(q+4)V+U=70$ and $de$ but not $al$ or $P'$; $\lambda/c=5/6$. This also disproves the claim in DE4 that these data always pass the local obstruction. Keep Theorem K, the tautological valuation using $R$, and the support assertion, not the blanket allocation.

**C5 — minor.** `e4_thmK.py 30`, `e6_thmG.py` and independent `referee_v1\audit.py` agree: 44/49 and 3/3 for K, 14/41 and 1/3 for the selected coprime part of G-de, leaving 34 with $n_0>b_1$. These counts are *not* tests of every consequence of G. Distinguished counts 9,965/9,985 and 1,605/1,605 also agree. The sentence characterizing all residual words as smooth is false. At $(8,8,15,50;52)$, $P'=960$, $q+4=56$: $7\nmid P'$ but $7\le8$. Even on the distinguished branch $(4,4,5,8,3248;3596)$ gives $q+4=3600$, $P'=640$ and external factor $3\le4$. Replace “every odd prime … divides” with “the forced product is at most $b_1$.”

**C6 priority.** In addition to NB12 see r03 A-fargap, lines 415–422: the same small-digit analysis already appears there. The r04 summary's NB9 bound $169/50$ is for even $q$ under that reduction's hypotheses; for odd $q$ the stated notebook constant is $13/4$, giving $\lambda<q-5/4$, not $q-69/50$. No box count depends on this.

**C7 — accept (COMPUTED).** I reproduced all seven intervals, with hit counts $4268,3226,2564,2130,1912,1772,1652$, all first hits at 2, total 17,524, and zero caps. The `DMAX` header is indeed off by one, the test is against $10^{25}$. Substituting $x=b(1+1/z)$ gives the submitted recurrence; the next leading coefficient is positive as the polynomial is negative at $b$ (the other root is negative). Primitive normalization and irreducibility give the exact fixed-point test, and replacing the radical by its integer square root preserves the floor. Monotonicity excludes any subsequent smaller tail after exceeding the bound. Independently counting $g\mid2a^2$ gives exactly 17,524. In fact a counterexample with $q\le10^{25}$ needs $k\ge10^6$ and thus $b_1\ge1000$, slightly stronger than reported.

**C9 — accept.** Independent exact enumeration `referee_v1\boxes.py` recovers $(162,1),(104,2),(172,3),(55,3),(36,1),(6,1)$ for exponents $(2,3)$ respectively, none from 4 through 10. The reported six minima and K/G counts all match. My code rejects nonintegral $E'/P''$ first (necessary from C8 with integral $t$); it uses $B_{n+1}=(q+2)B_n-B_{n-1}$ and $A_n=B_n-B_{n-1}$, forcing $E'/P''=A_n+B_n(q-t)\ge A_n+B_n$. For $n=2$ the divisor must be proper since $q-t\ge1$. For larger $n$ the increasing recurrence permits a finite scan. All outputs are independently checked using $\rho=al(al\,t+2be)/(ga(ga\,t+2de))$ from r01 C1(c), not the submitted `lam` code. No implication for $n>10$ is claimed.

**C11 — accept for the boxes.** Independent `referee_v1\boxes.py` finds 1,046 at $(4,25)$, then 5,143, 2,569, 1,613, 1,093 with the reported exponent histograms, zero ordered nonunits, and the unordered example with $n_0=20$. To verify completeness independently, divide $(E,G)$ by $g=\gcd(E,G)$ to get $(e,f)$, and put $h=H/\gcd(H,g)$. From $qg(et+f)=Ht^2$, $et+f\mid ht^2$, hence $et+f\mid hf^2$ and $\gcd(et+f,e)=1$. Split the allowed prime powers into two blocks, join divisors $u,v$ on $uv\equiv f\bmod e$, recover $t$, and test the original equation with order. The trace recurrence identifies the exponent once both coefficients of $\eta$ are integral (NB6). “Only known” should mean in the cited searches, not global uniqueness.

**C12 — minor.** W1 follows by multiplying the coprime forced factors and squaring; W2–W3 are C4. Retain W4 only as the exact valuation equality, corrected as above. These necessary conditions prove neither sufficiency nor a general wall. C9 starts with **integral** $r$ and fails (ii); it cannot show that failure is always nonintegrality of $r$.

## Relaxed search and dead ends

**C10 — minor for the stated divisor search, not an exhaustive search with both final digits rational.** `e9_fast.py` requires $d=q+2\mid N_2$, $d\ge4$, $d^2>N_2$. In particular $t=d-1-N_2/d$ is **integral by construction**. All genuine ordered words with integer $t$ satisfy those screens: $1\le t<q$ gives $2\le N_2/d\le d-2$. The screen on the reduced denominator of $\rho$ is necessary since it must divide $a^2$, and its least square multiple gives the exact final test. `e10_classify.py` and my direct recomputation from the largest disjoint run files agree on 723. I used forward states $(m+n\sqrt{k})/d$, not the submitted primitive quadratic triples; tested the whole prefix, fixed index and next digit, and continued even after fixation. The 337 good ghosts have $2b_1<r<2b_1+1$, 337 other rows have $r<b_{L-2}$, and 49 nongood ordered rows have the claimed prefix and next digit $\lfloor r\rfloor$, 44 equal to $2b_1$. `e8_ghost.py` reproduces both symbolic families; their excesses over $2m$ are $m/(m+1)$ and $2m/(2m+1)$. The report's “smallest” $k=21$ is for $L=5$ only ($13$ occurs at $L=6$). The $L=8$ box has zero relaxed hits, so not **every** box demonstrates compatibility.

**Counterexample to the broader relaxed reading:** prefix $(20,53,53)$, $q=15000$, $P''=56180$, $T_{L-1}=(61162,60049;58300,57240)$, $N_2=124632$. C8 gives

$$r=38981/22,\qquad t=194905/13,\qquad \rho=186/169,\qquad n_0=13\le20.$$

It is ordered, but $t$ is nonintegral, so excluded. The actual digits of $\sqrt{186}$ begin $13,20,53,53,1771,1803$. This is not a counterexample to Sykora. It shows why the count 723 must be qualified. The submitted summary's “only failing condition” also excludes the 337 unordered rows.

**C11 addendum — another nonunit (COMPUTED and directly verifiable).** In the expanded *unordered* length-four search with prefix digits at most 24 and $t\ge\max b_i$ over the prefix, `referee_v1\boxes.py` also found

$$ (1,19,1,1768;3468),\qquad T=(77,39;39,20),\qquad P'=19.$$

Here $E=3061$, $G=1560$, $H=6006$, and $3468(3061\cdot1768+1560)=6006\cdot1768^2$. But $\theta/P'=15/323\notin\mathbb Z$; $n_0=168>1$. Thus the uniqueness language is obsolete even with $q>t$ larger than the entire prefix. The ordered results remain unaffected.

* **DE1 — trivial_or_known.** The small-$u$ inequality is r01 B-chain C7 and the Pell equation is immediate. A fixed $(u,j)$ fixes $k$; that is not a proof against constructing families with varying $(u,j)$. The local formula contains $c$ explicitly; it is only once the *whole* word is fixed that (i) fixes $q$ and hence $c$.
* **DE2 — trivial_or_known.** A fixed $b_1$ leaves finitely many $k$, not a proven terminating test on every orbit. In the constant-prefix example require $s\ge2$ ($s=1$ gives $t=q$). The Cassini identity $G_{i+1}G_{i-1}-G_i^2=(-1)^i m^{i-1}$ follows by multiplying the previous difference by $-m$ starting at $i=2$. It gives the two displayed $H,K$ identities. Then $\gcd(K_{s-1},m(mH_s^2+2))=1$, so $K_{s-1}\mid n_0$ by cancellation of $2H_s$ in $t/c$; this is the cited coprime case.
* **DE3 — accept as an exact diagnostic.** The 337 ghosts cannot be genuine ordered connectors by fixed-point uniqueness. The 49 nongood near misses are not ruled out symbolically as a family. The five exceptions to the proposed interval are genuine; no general theorem follows.
* **DE4 — wrong as an explanation.** The C3 counterexamples and the 14 G-de eliminations among 41 odd-length $n=2$ words directly contradict the empirical assertion. Even passing a particular prime screen would not rule out all prime-by-prime arguments.

## Reproduction (COMPUTED)

From `research\oeis-a233592\rounds\r04\B-construct` run:

```powershell
py -B -X utf8 referee_v1\audit.py
py -B -X utf8 referee_v1\boxes.py
```

These do not import the author's code. The former reads round-1 rows and r04 raw relaxed rows, checks identities, local tests, the forward classifications and witnesses; the latter regenerates all C9/C11 boxes independently. I also reran `e1_check.py`, `e2_stats.py 4 25`, `e3_unit.py`, `e4_thmK.py 30`, `e5_nu.py`, `e6_thmG.py`, `e7_relaxed.py 3 10`, `e7b_relaxed.py 4 10`, `e8_ghost.py`, `e10_classify.py`, `e11_Kexact.py`, each with `py -B -X utf8` or equivalent bytecode suppression. For C7 I used the seven `fwd_scan.py K0 K1 25 400` intervals in the report. For C9 I reran `gen_unit.py L B 10 verify` for each table entry, and for C10 `e9_fast.py PL B LO HI` on the six ranges each encoded by `e9b_P3_600_*` and `e9b_P5_60_*` and full ranges for $(PL,B)=(7,14),(4,45),(6,13)$. All nonempty record sets matched, and the empty box was separately confirmed. `e10_classify.py` stops recording digits at fixation, so its “orbit leaves prefix” for the good ghosts is an artifact; continuing past fixation restores the full prefix.

For C11 I reran `nonunit_sieve.py 4 8`, `nonunit_sieve.py 5 24` (5,143, as reported), and its `solve_prefix` on both unordered witnesses. I stopped the redundant original batch after the length-five run took 1,106.7 seconds; the faster independent sieve had already finished all four boxes.

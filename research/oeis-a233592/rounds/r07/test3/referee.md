# Referee report — r07 test3 (H4)

**Overall: accept** the new necessary conditions, particularly C4–C6. No board step is closed. C9 is still a conjecture. The claimed window count and two arguments in the dead-end discussion need correction.

## Mechanical screen

I reran the author's `verify.py` (all four boxes), `sieve_stats.py` (both boxes), `search2.py` (including the length-two boundary), and exercised the original `search`, `search2`, `wsearch`, `nearconst`, `height_sieve` and `support_stats` workers on small boxes. The counts below come from a **separate full-box enumeration**, not extrapolation from those runs. Reproduce from `test3` with `python -B referee\check.py` (SymPy; no author imports).

The checker builds matrices from the right. Write $K=2BD$, $H=2AC$, $s=\gcd(E,K)$, $e=E/s$, $y=K/s$. Since $s(et+y)\mid Ht^2$, one has $et+y\mid (H/\gcd(H,s))y^2$ by multiplying by $e^2$ and reducing modulo $et+y$. This divisor is coprime to $e$; split its candidate prime powers across two lists and match complementary residues modulo $e$. Check integrality and digit inequalities directly. Thus there is no truncation of $t$. I tested the radicand condition directly at **every** $1\le a\le b_1$, without the author's square-multiplier routine.

| $L$ | cap | words ($b_1\ge2$) | strong exceptions | minimum height ratio |
|---:|---:|---:|---:|---:|
|2|400|0|0|—|
|3|120|7140|6|49/6|
|4|40|2762|1|325/224|
|5|40|21167|0|429/196|
|6|20|8899|0|2009/12|
|7|13|4460|0|87|
|8|11|4414|0|148925/4|
|9|9|3114|0|1958775/4|

The ratio is $H(\rho)/[b_1(b_1-1)]^2$. Zero violations of the sharpened four-way bound, zero integer radicands. The auxiliary boxes including $b_1=1$ reproduce 395, 1067, 758, 623 and 11820, 5333, 3443, 3185. Near-constant counts 1311, 765; minima $55/49,1859/100$ and second value $1128/25$ at $L=5$. The sieve exclusion vectors (C7, ceiling, height, smoothness) are $(247,1589,2534,2533)$ of 2534 and $(57,1338,1394,1394)$ of 1394.

## Proof audit

* **C1 — trivial_or_known.** The expansion of $FG$ gives $2W$ beyond the leading term, the signed determinant is $2(-1)^nP$, and stripping the first letter gives the six shift identities. Iterating the gcd divisibilities ends at the stated distinct bases (one letter for $I$, empty for $J$). Mapika's matrix has rows $(aC,aD)$ and $(A,B)$; his test gives precisely $kAF=a^2CG$. The conjugated involution has the stated matrix, fixed rays and determinant. Correct elementary reformulation, not an additional orbit obstruction.
* **C2 — accept.** Each of the four numerator–denominator pairs is coprime by column primitivity or dividing out the full crossed gcd. A prime of $R$ avoids $T,Y,U$ and conversely, proving coprimality with the primitive determinant and the valuation addendum. The nontrivial extra cancellation $RT\mid W$ follows separately from $W=tAD+BG=tBC+DF$ and $\gcd(R,T)=1$. Substitution gives all three $W'$ equations, including the factor 2 in the difference.
* **C3 — trivial_or_known.** This is Mapika's condition/dossier §2(c) with the first-digit sharpening already in r06 test1 C5. The endpoint inequality at $g=2a-1$ is strict, and the decrement argument is valid. For necessity at the least multiplier, $(1+1/a)^2$ decreases in $a$. Conversely the inequality places $\sqrt{k}$ strictly between $a_0$ and $a_0+1$, giving $x_1>a_0$ and thus the required digit order. Tiny correction: for $n=1$, $B=D$, but $A<C$ and $B\le D$ suffice.
* **C4 — accept.** Each gcd in $\Delta$ divides the determinant $2P$ in absolute value. Outside $\Delta$ the only possible nonempty supports are subsets of one of the two diagonals; subtracting the smaller valuation gives the asserted positive and negative parts. At any prime, at most one of $b,d$ and one of $f,g$ contributes, so the four pairwise gcds indeed multiply to $\gcd(bd,fg)$. Squaring the cancellation factor yields the exact height identity. The products, not necessarily their individual factors, are determined by $(q,t)$.
* **C5 — accept (mathematics).** $H(\rho)\le XUYV\le a^2k$ gives strictness. Both $\rho$ and $1/\rho$ are at most the height; taking square roots gives the claimed window, even with a stronger lower endpoint by a factor $\sqrt{(q+4)/q}$. C1 bounds $J$ and C4 gives smoothness, since outside $2Pt$ the primes of $q,q+4$ are disjoint. The new ceiling is branch-independent. The implementation remark about exact enumeration is false; see below.
* **C6 — accept.** For $p\nmid2Pt$ the valuations of $W$ are those of $AC$ and $FG$ minus those of $q$ and $q+4$ respectively. At least one subtrahend is zero. The minimum is precisely $v_p(RT)$ by C4, also for empty support. C4 or the two $W'$ equations now give the remaining conclusions.
* **C7 — accept.** If $p\mid b_1$ avoids $CG$, the numerator $AF$ carries at least twice its exponent in $b_1$. Hence the prime-to-$CG$ part divides $a$. The strict first-digit bound rules out this being the entire digit. Reduction modulo $p$ gives $CG\equiv b_2^2 C_3G_3$, including the empty suffix at $n=2$.
* **C8 — accept** for the specified finite boxes, not for an infinite isolation claim. All substantive counts and minima in §4 match. `nearconst.py` ranks by floating point, but the independent exact fractions confirm the comparisons. `verify.py` does not literally assert every subclaim on every large box; the independent checks cover the relevant identities.
* **C9 — no_proof.** The conditional implication is valid using C5 and the known short cases. Neither the universal lower bound nor H4's original strong bound follows from the data. In the current notebook the length-four non-unit exclusion is r06 test3 (second bullet under NB19–NB21, i.e. NB20), not r06 test2.
* **C10 — wrong as written.** The norm and Farey formulas are correct, but the full-unit orbit assertion and reported window count are false. The underlying limitations are narrower than stated:
  1. Multiplication by a norm-one unit need not preserve divisibility of the two coordinates by $cXV,a$. For $(2,2,2;48)$, $q=64$, take $(X,Y,U,V)=(1,1,9,17)$, $(R,T)=(8,11)$, $c=1,a=3,k=17$. The point $136+33\sqrt{17}$ multiplied by $33+8\sqrt{17}$ has second coefficient 2177, not divisible by 3. A finite-index subgroup congruent to 1 modulo $acXV$ does preserve the lattice and gives unbounded positive solutions of the norm equation alone. This says nothing about realizing them by digits.
  2. The cited lower bounds on gcds do not prove the required upper bound. Instead $\gcd(RX,TU)=\gcd(b,f)\mid bg-df=\pm m$. Therefore $\gcd(RX,a)\gcd(TU,a)\mid a\gcd(RX,TU)\mid am$. So the Farey inequality really is automatic.
  3. The parity statement and $H(\rho)\ge u$ hold; these do not exhaust all possible local restrictions. For the same $(t,q)=(50,52)$, prime 13 outside both exceptional sets occurs in $X$ for $(8,8,15)$ but in $Y$ for $(2,2,6,15)$. C4 determines product valuations, not the whole split.
  4. The individual near miss is valid: $tI/J=33/7$, $\rho=297/13$, height 3861. But at $L=5$, cap 24, of 4452 words only **5** satisfy the loose two-sided J-window and **2194** satisfy the loose ceiling $tI<\gcd(t,2)Pb_1(b_1+1)$. **2274** is the count from `tails_window`'s superset $t\le\lfloor2Pb_1(b_1+1)/I\rfloor+1$. For example $(3,3,8,9;3465)$, $q=3815$, $I=3$, passes the buffer but $10395>7776$. No genuine candidates are lost; the distinction affects the reported statistic, not §4.
  5. The small-length counterexamples and the displayed family through $m=15$ check out.

The accepted output is an all-branch sieve. No argument here proves that a candidate inside its window has sufficiently large height.

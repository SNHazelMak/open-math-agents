# Referee v1: B-pell-odd

**Overall: accept for new partial results, not a proof of H1.** C1–C3 and C5 are accepted. C4 is a correct specialization. The window claims in C6(c) and C7 are false; C8 is conjectural. Referee C9–C10 explain the observed exceptional triples without assuming Sykora's conjecture.

## PROVED — scope and algebra

**C0 (scope).** The indexing agrees with `upstream/oeis-a233592.R1.lean` lines 1084–1100 and 1119 ff.: $n=L$, the word includes $a$, $t=b_L$ and the least tail starts at $L+1$. The extra H1 non-squarefreeness assumption is not needed. One small omission in §1: the radicand equation by itself is not the full verification of $x_0=\sqrt k$. Here is the check. Use $A,B,C,D$ at length $L$, $s=t\alpha/q$, so $s^2=ts+t^2/q$. For $r=(As+B)/(Cs+D)$ the numerator of $r+r'$ is
$2ACss'+(AD+BC)(s+s')+2BD=-Ht^2/q+Et+G=0$
by the exact divisibilities in H1. Neither denominator vanishes since $q(q+4)$ lies strictly between $(q+1)^2$ and $(q+2)^2$. The squared numerator and denominator, after eliminating $s^2$, have linear coefficients $A(At+2B)$ and $C(Ct+2D)$; as $r^2$ is rational, their ratio is $r^2=k$. Positivity fixes the sign. Also $m^2<k<(m+1)^2$ and $t<q$; the backward floor argument is valid. Thus NB13 (integral nonsquare $k$, genuine least tail, distinguished branch, $L\ge4$) applies. F1 and F4 agree with r04 A-global C1, using $L-1$ even; F2 is precisely the odd specialization of NB13. In F3 take $i\ge1$ for the strict bound and use $U'_1=a-\sqrt k$ separately.

**C1 — accept (necessary conditions).** The rationality argument works because conjugation fixes the quotient and $1+\epsilon\ne0$. Squaring loses no sign. Reducing the resulting positive ratio gives the stated $P,Q$ and $D=4(q+4)/g^2$; $\gcd(D,Q)=1$ indeed yields $D\mid4u$. The formulas for $X,c,\epsilon$ then agree coefficientwise. NB13 gives $z\widetilde A=jP''$ and positive $f,w_L$, so $Q\mid fC$ and the new bound, including the factor $1/D$, follows. The product in (e) has the correct positive sign. These deductions build on NB13–14; the primitive normalization and prefix bound are useful additions. Delete the extra “exactly when” remark if meant as a converse: the norm divisibility alone does not identify the prescribed $\epsilon$ or a tail. If the generator already has quotient $\epsilon$, the branch assumption is built in.

**C2 — accept.** Using the negative determinant at $L$ gives $q=2A_LD_L/P_L$; the positive determinant at $L-1$ gives the correction $-2$, hence $q+2=2(j/z)C_L$. This agrees with NB14's one-parameter generator. Since $j/z>1$, both strict inequalities follow, and $R^2-u=4u/q>0$ makes the inversion unique. Unlike the previous finiteness result NB10, the count is uniform in the prefix: each $(f,u)$ leaves at most one completion; this does not assert existence or uniqueness without fixing the pair.

**C3 — accept.** The rational part of $U_L$ is $zuc/2$, a multiple of $a$. Taking the gcd of the two allowed numerators and likewise of the two denominators yields (b); for odd $q$ the two factors are coprime as used. In (c), $j\mid fX$ is NB13, not new. Since $\ell$ is odd, $X\equiv0$ implies $\ell\nmid uc(q+4)$; the valuation equality also follows directly from C1(a). Both summands of the norm are divisible by $\ell^2$. Reduction in $\mathbb F_\ell[T]/(T^2-u)$ suffices to give exact order four, since $-1\ne1$. This avoids treating $\mathbb Z[(1+\sqrt u)/2]$ as an order for $u\not\equiv1\bmod4$.

**C4 — trivial_or_known (correct specialization).** The listed $(u,f)$ are already NB13. Multiplying out the length-four matrix gives the displayed $\widetilde A,C_3,C_4$; dividing $w_5$ by $P''$ gives the four reciprocal terms including $1/(b_1b_3)$. Parts (iii)–(vi) are direct C1–C3 substitutions, with $N_5=\gamma^2D$. The parity check uses square residues $0,1,4\bmod8$ correctly. These are necessary tests, not a length-five exclusion.

## COMPUTED — exact checks

All referee commands below are run from `B-pell-odd\referee_v1`, with the author's scripts copied there to keep outputs separate. `py -B -X utf8 audit.py gap windows egypt ranges` runs independent checks (output `independent.log`). It inverts the prefix matrix instead of iterating the author's triples: $x_i=(D_i\sqrt k-B_i)/(A_i-C_i\sqrt k)$, hence the integer numerator used for its floor is $(-1)^i(k C_iD_i-A_iB_i)+\lfloor P_i\sqrt k\rfloor$, with positive denominator $|A_i^2-k C_i^2|$. Every decision is integral.

**C5 — accept.** `scan_s1.py` correctly rationalizes after taking the floor; conjugation stays negative under the map, hence $p-bd<s\sqrt k$ and $p-bd>-s\sqrt k$, so the denominator stays positive. Irrationality makes the `isqrt` floor exact. The code checks after multiplying $L-1$ digits, inclusive in both endpoints of each $j$ range. `py -B -X utf8 s1_all.py 200000 9` and `audit.py ranges` agree: only $(L,k)=(6,3125),(6,142805)$ hit; no odd hits. The independent code also found no hits through $j=10000$ for each of the stated $(L,u)$ pairs. The inequality counts are finite frequencies, not a proved positive asymptotic density.

Full rerun: `Copy-Item ..\*.py .` then `py -X utf8 run_scans.py 8` and `py -B -X utf8 compare.py`. All 50 jobs exited successfully (`rerun.log`). The comparison verifies equality against both individual logs and `out_s1_ALL.txt`, the entire squarefree index set, and zero (S1) counts. The 5, 15, 30 jobs at $L=5,7,9$ therefore reproduce the stated bounds $j>10^7,2\cdot10^6,10^6$, respectively, using NB13 to restrict $u$. The duplicate scripts and per-job transcripts were removed after comparison; rerun the copy step to reproduce them.

**C6 — wrong as a combined claim, with (a), (b) and all raw counts confirmed.**

* **(a) accept.** `py -B -X utf8 verify_identities.py 5 12 400` and `py -B -X utf8 verify_identities.py 7 5 150` returned 58,855 and 12,754, respectively, with no skipped squares or assertion failures. “Asserts every algebraic statement” is loose: e.g. the script tests $X$ and valuations but infers the residue of $\epsilon^2$. My `py -B -X utf8 proxies.py` builds the continuants in reverse, derives $j/a$ as the reduced ratio $c\widetilde A/((q+4)C)$ (minimal scale since $u$ is squarefree), checks the original radicand equation and additionally tests the residue directly in coordinates. Counts agree; 5,278 and 971 odd-$q$ words respectively. Ordering here is only of the inner digits, not of the scaled proxy $a$.
* **(b) accept.** `py -B -X utf8 egypt5.py 2 1 300`, the same command for 7, and `py -B -X utf8 egypt5_full.py 2 1 300` reproduce the counts and all negative $b_4$. The $b_1$ stop is valid by monotonicity of $3/b_1+1/b_1^2$; the $b_2$ stop uses an increasing denominator after cancelling the factor $b_2$. My `audit.py egypt` uses $x=b_1,y=b_2,v=b_3$, $h=x-z$ and enumerates factor pairs $(hy-zx)(hv-z(x+1))=z^2x(x+1)$. The window gives $h>0$, $x\le3z$, and $y\le v$ gives $0<hy-zx\le z(x+1)$. Testing $4kC^2/(A^2-kC^2)$ directly gives 11 of 67,088 for $u=2$, none of 829 for $u=7$. In particular $(16,33,33)$ gives $q=39200$ and $b_4=-17/594$.
* **(c) wrong.** `py -B -X utf8 egypt_orbit.py U 300000` for each stated $U$ reproduces 0, 0, 372, 0, 0. But it does not test the window and prints only 25 hits. `audit.py windows` verifies **all 372 satisfy** $b_1>j\sqrt5$ and also $b_1>(z'+1)\sqrt5$ for inferred $z'=P''/w_5$. All have $f=1$, $b_1=b_2=x$, $b_3=4(x+1)$, $z'=4x/9\ne j-1$. Even adding the upper cutoff $x^2\le(j-1)(3x+1)$ leaves 91 hits. For example `py -B -X utf8 -c "from audit import orbit; print(list(orbit(8811,5,4)))"` gives $(19701,19800,19800,79204)$; $5\cdot8811^2=388168605<392040000=19800^2<523322810=8810(3\cdot19800+1)$. What fails is $8800= z'\ne8810$, not the window. This correction does not undermine C5.

The ancillary scripts were exercised with `scan_odd.py 2 5000 9`, `defect_dist.py 2 5000 5`, and `qint_nongood.py 2 1000 6`. `defect_dist.py` sorts by a float, not merely prints one; no claimed exclusion uses that sorting.

## DEAD END and CONJECTURED

**C7 — wrong as stated.** No growth contradiction follows from the reported bounds alone, but the assertion that the window always contains order $\log C$ Pell coordinates is false. In the size test take $u=2,f=1,z=8$, the Egyptian prefix $(16,33,33)$, $C=18480$, and $b_4=3C$. C2's digit formulas alone give $t=2305195200$, $q=2305235590$, with $2Cb_4<t<q<8C^2$. For $D\ge2$ the proposed interval is empty; for $D=1$ it requires $3C^2\le4Q^2\le4C^2$ with $P^2=2Q^2+1$. `audit.py gap` exhausts all $1\le Q\le18480$: no such $Q$. This is a counterexample to the **window argument**, not a claimed genuine orbit; imposing C1's exact equality is precisely an extra obstruction. More generally $b_4=3C$ keeps the endpoint ratio fixed, not growing, even for the unbounded Egyptian family $(2z,4z+1,4z+1)$ with $z\ge8$. Indeed $w_5/P''=1/z$ and $2z>(z+1)\sqrt2$; for $D=1$ any two positive Pell solutions in this interval would have unit ratio at least $3+2\sqrt2$ (their quotient is integral of norm one, with positive radical coefficient if larger than one), whereas $P+Q\sqrt2$ changes by at most $2/\sqrt3$. Thus even a logarithmic lower bound is untenable.

C2 fixes a parameter **for fixed prefix and pair**, not globally. C3(c) correctly obstructs cancellation at the given primes. If the local “index” argument is retained, use a new symbol for the base unit (the report's $\eta$ is already $\epsilon$), and require its reduced order divisible by four. C6(b) shows only that (i)–(iv) do not suffice; other constraints besides ordering or orbit floors are logically possible. In particular the examples also fail integrality of $b_4$.

**C8 — no_proof.** Correctly labeled as conjectural. NB13 makes (a) sufficient, not necessary for the desired exclusion. At $L=5$ on the stated restricted set of $u$, (b) would preclude (S1) using the defect bound or the elementary bound on $f$ if $b_1\ge a+1$; its digit divisibility is not equivalent to (S1). The probability estimate has no stated model and no proof. The experiments do not close any odd length.

## C9 — PROVED (referee correction to C6c)

There is a uniform reason why **none** of the observed exceptional triples can satisfy (S1), independent of the window or a least-tail hypothesis. In any nonsquare orbit, suppose $(b_1,b_2,b_3)=(b,b,4(b+1))$. Then (S1) at $L=5$ is impossible.

Put $d=k-a^2$, so $1\le d\le2a\le2b$ by the initial floor and monotonicity. From $x_2=b/(x_1-b)$ and $x_3=b/(x_2-b)$ one has $x_1=b+1-1/(x_3+1)$. Also $a/(a+\sqrt k)=x_1/(2x_1+1)$, so

$$
\frac{2a^2}{d}=x_1-\frac{x_1}{2x_1+1}
=b+\frac12+\frac1{4x_1+2}-\frac1{x_3+1}.
$$

Both final fractions lie strictly between $0$ and $1/(4b)$ because $x_1>b$ and $x_3>4(b+1)$. Their difference has absolute value less than $1/(4b)\le1/(2d)$, yet is a multiple of $1/(2d)$. Thus $4a^2=(2b+1)d$, and $4j^2u=(2b+5)d$.

Now $w_5/P''=9/(4b)$ for this triple. If (S1) holds, $f=j-jP''/\widetilde A=9j/(4b+9)$ is an integer. Then $2b+5\mid4u(9j)^2=4uf^2(4b+9)^2$. Since $2b+5$ is odd and $4b+9=2(2b+5)-1$, this forces $2b+5\mid uf^2$. But $j\sqrt u=\sqrt k<a+1\le b+1$ gives $0<uf^2<81/16<2b+5$, a contradiction. This proves the restricted (S1) exclusion for every $u$, not the general C8 conjecture.

## C10 — PROVED and COMPUTED (referee explanation of the 372 hits)

**PROVED.** With the same triple, $u$ is the squarefree part of $(2b+1)(2b+5)$ since $k/a^2=(2b+5)/(2b+1)$. The product is $5\bmod8$, hence $u\equiv5\bmod8$ as odd squares are $1\bmod8$. This proves C8(b) for this shape. When $u=5$ the extra condition $w_5\mid 2P''$ means $9\mid b$. The factors $2b+1,2b+5$ are coprime and the first is $1\bmod3$, so the latter must carry the squarefree factor 5. Write

$$
2b+1=r^2,\qquad 2b+5=5m^2,\qquad 5m^2-r^2=4.
$$

Here $r,m$ are coprime positive odd integers. Thus $(a,j)=h(r,m)$, and the floor condition is $4h<m\sqrt5+r$. As $r<m\sqrt5<r+2$ for $r\ge1$, this is exactly $1\le h\le(r-1)/2$.

Conversely, take such a pair and scale, with $b=(r^2-1)/2$ a positive multiple of 9. The floor is $a=hr$ and $x_1=r/(m\sqrt5-r)=b+1-\delta$ with $\delta=2/(m\sqrt5+r)^2<1/(4b+2)$. Hence $x_2=b/(1-\delta)$ has floor $b$, and $x_3=(1-\delta)/\delta=1+4x_1$ has floor $4(b+1)$. This proves the parametrization for this digit shape alone.

**COMPUTED.** `py -B -X utf8 audit.py families` enumerates all odd $m\le300000$, checks $5m^2-4$ by integer square root and verifies every allowed scale $h\le300000/m$ by the inverse matrix. Pairs $(r,m)$ and counts: $(199,89):99$, $(521,233):260$, $(64079,28657):10$, $(167761,75025):3$. Their sum 372 matches the independent unrestricted orbit count. No assertion is made that other shapes are impossible outside the checked range.

# Round 10 — T2 distinguished, adversarial referee

**Overall: accept** (best new result). The explicit converse with **two** integrality conditions is sound, and the new finite scans and counterexamples are useful. The proposed correction to the Legendre regime is false. Neither of the requested lengths is closed. I checked the Lean hypothesis list, the notebook and the underlying reports, especially r05 B-pell-odd C1–C2, r06 test1 C5, r07 test2 C1/C5, r08 test1 C1/C3 and r09 C-H1-n8 C1–C3/C7 and its referee.

## COMPUTED — first-pass mechanical screen

I used `py -X utf8 -B` from the team directory. The following reruns passed:

- `s1\identities.py`: 3,600 trials. The script checks the terminal equations only when the forced rational last digit is positive; this is not 3,600 instances of every hypothesis.
- `s1\zscan.py 2 120 12`: 13,246 radicands, no hits; extending to 300 gives 86,294 with no hits. `s1\divtest.py` and `s2\p1surv8.py`: 394 archive entries, no hits in either test.
- `s2\pellforms.py 20000`: 588,344 targets, 43,856 in Legendre's range and 30,400 further convergents. `s2\rcfprobe.py 150`: 20,975 radicands, indices 4–8 give 229, 59, 1, 1, 1. `s2\rfprobe.py 200 10` agrees at the reported precision.
- `s2\converse_check.py` at all four stated settings: 3, 1, 0, 0 integral instances and no algebraic failures. **Not** instances of the whole Lean hypothesis list: every printed example begins with 9 followed by a smaller digit and has $k>99$. The script omits ordering, radicand range, the squarefree exclusion and an explicit $t<q$ check, and skips first digit 1.
- `s2\p4check.py 400 11` and `s2\pellside.py 400 10`: 1,296 events; P4 exact, no integral beta or z. `s2\l8event.py` reproduces the event at 13,889,389.
- `s2\odd7.py 8 2 2`: 25,768 words, 421 local survivors, 16 also in the positive window and no completions. I read the stored larger runs rather than treating these partial reruns as replications at the full bounds.

### Independent checks and computational verdicts

- **S2-C-pellforms — accept.** The loops cover the stated box, not only distinguished or even genuine prefixes. Integer trial division extracts the full square part. The regular continued fraction (RCF) loop runs past the denominator of interest; the squared comparison correctly handles the sign before squaring. The script checks the numerical target identities, not P2(5), which requires an actual distinguished word.
- **S2-C-rcf — accept.** `py -X utf8 -B referee\audit.py 1500` computes digits by inverting each prefix matrix, not iterating the team's surd recurrence. Its RCF loop stops by denominator, not at 400 iterations. The five reported counts are exact. The three norm-minus-one examples check out; for 15358, $(N,h)=(5066717639,40884564)$ has signed norm $-47$.
- **S2-C-pellside — accept.** The same independent scan uses $F=|A'^2-kC'^2|$ and tests $F\mid4\min(A'^2,kC'^2)$. Through $a=1500$ it gives the same 775, 5,524, 4, 0, 1 events at lengths 5–9, none at 10 or 11. Both coefficients of P4 and equality of beta with the r07 Newton digit hold on all 6,304; none has integral beta. I independently checked all the listed length-7 and length-8 witnesses, and summed the contiguous archived chunks (not a full rescan to 5,000). They give 2,248, 24,038, 6, 1, 1, totaling 26,294 with no integral z. The reported decimal defect intervals are rounded summaries, not rigorous enclosures (e.g. 0.000367 rounds to 0.0004).
- **S1-C1-C2 — accept.** The independent scan also tests the matrix versions of z through $a=1200$, $5\le L\le10$; the team rerun covers the smaller stated extended-depth box. The archive divisor check tests all positive divisors without the r09 lower bound.
- **S2-C-P1-n8 — accept.** I also reversed the matrix multiplication, reduced $A'/C'$ and tested $R_0\mid4k_0$ (equivalent here) on all 394. Every $h>1$ and none passed. None of the 394 reduced fractions is an RCF convergent of $\sqrt{k_0}$ either. The archive is a fixed list, not an all-prefix theorem.
- **S2-C-odd7 — accept** for the stated non-good, strictly increasing box. The author's bounds work because $P(I)/\prod I$ is a sum over independent sets of the path (r08 C3), decreasing in every digit, and adding a digit strictly increases it. For $p=P_2$, $m=P_3$, the final equation is $Ubw=zepw+zmb$. Both shifted factors are positive and their product is $z^2epm$; each divisor yields at most one ordered pair. The local tests use the correct remote sublists, including empty endpoints. The stored totals give 1,547,718 words. I did not repeat the full unrestricted 35-minute run.

`py -X utf8 -B referee\egypt.py 8` reproduces all six nonempty bins of the smaller scan by direct fourth-digit search. It also **independently enumerates all local survivors through $H=24$**. For a partial list of product $J$ and continuant $P$, each of $r$ remaining digits adds at most $H/(zx)$ to the normalized continuant, where $x$ is the first missing digit. Hence $x\le rHJ/(HJ-zP)$. For the local scan put $p=cd+c+d$, $T=Hcd-zp$, $V=zd(c+1)$. The fourth vertex gives $b\mid zp$; set $l=zp/b$. Then
$$
w\big(e(T-l)-V\big)=zpe+V.
$$
Enumerate $0<l<T$ and $d<e<b$, requiring positive denominator and $be(T-2l)<V(b+1)$ (exactly $w>b$). This yields 3,943 wrong-sign, 10,150 positive outside-window and 552 in-window local survivors. None passes divisibility, even allowing negative signed norms. This check does not rely on the team's divisor enumeration.

The same script independently reconstructs **one** positive Pell event outside the window: $u=5,H=24,z=23,k=2880$, prefix $(53,66,79,88,299,1495)$, $(N,h,R)=(1560,29,11520)$. Indeed $h^2\le R\mid4k$ bounds $h$ and the strictly increasing expansion of $N/h$ is canonical by backward substitution. The last adjacent gcd is 299, not a divisor of 23. This word is not genuine. The claim in §3.7 that P1 kills *every* Egyptian prefix is thus incorrect; read “every local survivor.” The scan adds no exclusion of genuine cases beyond r05 B-pell-odd C5 (in the notebook's NB16–NB18 group).

## PROVED — algebraic audit

**S2-P1 — wrong as a combined claim; retain the divisibility.** Coprimality gives $(R,h)=1$ by reduction modulo $h$, hence $R\mid4k$ and then $R\mid4\gcd(k,N^2)$. The valuation comparison is valid, including at 2. The final bound is already in the conference digest, and the two divisibilities follow from r08 C1. The alleged correction is false. Since $R$ is an integer, $R<\sqrt k$ implies $R\le a$. On a genuine prefix of length at least two, $N/h>a$. Even without genuineness, $N<ah$ would imply
$$
kh^2-N^2\ge (a^2+1)h^2-(ah-1)^2=h^2+2ah-1>a.
$$
Thus $N/h\ge a$ and $2R\le2a<\sqrt k+N/h$. Moreover $4\sqrt u\,\gcd(N,j)^2<j$ in the digest is **equivalent** to the team's $4u\gcd(N,j)^2\le a$ by multiplication by $\sqrt u$ and integrality.

**S2-P2 — trivial_or_known.** Correct. The square of the denominator of $4Nhj/R$ in lowest terms divides squarefree $u$. Positivity fixes the sign after squaring the slope. Reducing it gives $G$, and substitution gives the stated $R$; the divisibilities follow by cancellation. Comparing coefficients gives the two formulas involving alpha. In fact $G=c/h=4Nj/R$, immediately yielding the sigma identity. These are r08 C1's table and direct algebra with r09 C1. In both parities one can even remove the common factor $\gcd(q,4)$ from the integer divisible by $h^2$, by reducing $N^2/h^2=kq/(q+4)$ or $k(q+4)/q$ first (cf. r09 referee).

**S2-P3 — trivial_or_known.** Correct with the stated strict inequality, positive coprime numerator and denominator and irrational square root. This is Legendre's theorem exactly as in the digest.

**S2-P4 — minor.** The signed intermediate equality must read
$$
A'-C'\sqrt k=\frac{(-1)^{L-1}\pi'}{C'x+D'},
$$
not $(-1)^L$. The absolute value, both quotient formulas and their coefficients are correct; the first equality after absolute values is also r07 test2 C1. The size consequence is for **even** $L$ with integral $e,z$ as in r09 C1, not an odd-length formula. Indeed $B'=Ne+z$ gives $h\sqrt k=N+z/y$ and the stated $R$. To justify the first integer size test, write $M=g w_{L-2}+e<y$. Since $R\ge1$,
$$
y\le z(N+\sqrt{N^2+1})<2zN+1
$$
using $z<a<N$. Thus $M\le2zN$. The direct upper bound is $R<2zN/M+z^2/M^2$; do not discard the last term without an argument.

**S2-P5 — accept** for the quantified statement, not the “one integrality” slogan. Take $L\ge5$ for the Lean comparison. The orbit and exact terminal quotient follow from r06 test1 C5 or r07 test2 C1 using ordered positive digits, $s\le t<q$, both exact divisions and the radicand equation. For the *same* $q$ on the Pell side, cite r08 test1 C1 or derive the formulas below; integrality of an arbitrary $q$ alone would not suffice. The rational and irrational coefficient comparison gives beta and $s/t=\pi'/(2A'C')$. The converse is sound: $0<\alpha-q=q/\alpha<1$ and $A'>\pi'$ for prefix length at least two, so the first floor is beta. Then $t>0$, and $q-t=2A'D'/\pi'$ (even) or $2B'C'/\pi'$ (odd) is positive. With integral $t$, the next floor is $t$, since $0<t/\alpha<1$. The next quotient is exactly $\alpha$. This gives **least** onset $L+1$ because $t<q$.

Novelty: with $F=|A'^2-kC'^2|$, beta is identically
$$
\frac{2A'\pi'/F-D'}{C'}\quad(L\text{ even}),\qquad
\frac{2kC'\pi'/F-B'}{A'}\quad(L\text{ odd}).
$$
These are precisely the Newton digits $d^*$ in NB23 (r07 test2 C1), and the Pell-side condition is the integral-trace test in r07 C5. The useful addition is the explicit **reverse implication to a tail**. Do not infer integrality of $t$ merely from beta. Even the algebraic implication fails without genuineness: $(10,1,2,3,1)$ at $k=291$ gives $(N,h,R,z,q,\beta,t)=(17,1,2,3,578,2,1360/3)$. This is not a counterexample on a genuine orbit.

**Further check on K3.** At each $L\ge5$ the converse actually recovers the distinguished Lean conditions. Append $s=\beta$. Then $G/\delta=2A'C's/\pi'=t$ and, by the determinant sign,
$$
\frac{Ht}{E+\delta}=
\begin{cases}
2A'(C's+D')/\pi'&L\text{ even},\\
2C'(A's+B')/\pi'&L\text{ odd},
\end{cases}
$$
which equal $q$ by the beta formulas. In this display $G,H$ are Lean's full-word quantities. The radicand equation follows from comparing the irrational coefficient after squaring $\sqrt k=M_L(x_L)$ and substituting $x_L^2=t x_L+t^2/q$. Ordering comes from the orbit. A good gap or the upstream squarefree-terminal case would give onset at most two, impossible here. Thus K3 and the distinguished assertion at this length are equivalent, not a newly excluded family.

**S1-L1-L2-Cor3-L4 — minor.** The algebra is correct. The Lean norm lemmas give the two roots, and the discarded pole is negative. Substituting the other root gives the coordinates and the sign of $R$ by positivity. For the trace and the odd converse one can use the last display: the odd quotient reduces to $2C'A_L/\pi'=4kh^2/R$, the even one to $2A'C_L/\pi'=4N^2/R$. On the odd side $B_L^2(k C_L^2-A_L^2)=k\delta^2$ factors as $A_L[kD_L(B_L C_L+\delta)-A_LB_L^2]=0$ using $B_L C_L-\delta=A_L D_L$. The bracket vanishes precisely when the radicand equation holds, by substituting $t=2B_LD_L/\delta$ and canceling $2C_L/\delta$. This verifies the converse without experimental assumptions.

The omega chain follows by reading the two previous columns and taking norms; the end-digit argument uses $w\mid eh,Ne+z$ and $w'\mid(g-e)h,N(g-e)-z$. The odd floor estimate is valid since $C'>a^5$ at $L\ge7$, $a\ge2$, so $2(a^2+2a)/(a^6-2)<1$. The integral $s,t$ formulas are not themselves new: compare r05 B-pell-odd C2 and r07 test2 C1. Credit the floor estimate and explicit converse, not the claim of full Lean instances (see mechanical screen).

## DEAD_END — scope of the counterexamples

- **S2-D1 — major.** The unrestricted nonconvergence claim is false, but the digest asks about *distinguished* or *Egyptian* prefixes. No listed counterexample has integral z. Nonexistence of genuine Egyptian RCF convergents is implied by K1, not known equivalent to K1. The 7.5% is a frequency over an unfiltered finite box, not a coverage bound on distinguished words.
- **S2-D2 — minor.** The existence claims are correct and refute a pure absence-of-Pell-events route. The claim that one must exclude the Pell side for all non-genuine Egyptian words is false (see $k=2880$); on genuine words one must exclude the conjunction, not necessarily beta alone.
- **S2-D3 — accept.** Exact defects at 641474 and 13889389 are $116768/68891$ and $11919174767694/6823856815649$, both greater than 1. The prefixes are strictly increasing; the reduced norms are $-2,-1$ respectively.
- **S2-D4 — no_proof.** r09 C7 supplies a separate local last digit at each prime plus the crude bound for one length-eight prefix. This does not exclude arguments using a fixed radicand, coupled congruences, the exact orbit, or other digit products, much less all lengths at least seven.
- **S2-D6 — accept.** At 13889389, $(N,h)=(127157353516805418,34119284078245)$ has signed norm $-1$, and beta is $32213483819797212122953/627794827039708$. This directly rules out absence of genuine length-eight Pell events, not absence of distinguished words.
- **S2-D5 — no_proof** as a structural claim. The random-event language is heuristic; conductor decreases do not prove absence of other constraints.

## CONJECTURED

**K1, K2, K3 — no_proof** as universal assertions, appropriately labeled conjectures. K1 includes the earlier odd nonintegrality conjecture of r05 B-pell-odd C8a. The archive supports K2 only on its finite sample. P5 supplies a characterization for K3, not an exclusion. No change to the verified preperiod bound or the open Lean steps follows.

# Referee report v1 on `rounds/r03/C-nonunit/report.md`

**Overall verdict: accept.** C2, C4 and C5 are correct, rigorous and new. C1 is correct with small fixable gaps (minor). The computations in C6 and C7 reproduce exactly with independent code. C3 restates round‑1 B‑chain C4 (NB6), so it is trivial_or_known.
**Neither goal of the board step is achieved, and the report says so honestly.** (1) It does not prove that $\eta\in\mathbb Z[\omega]$; C8 is a dead end. (2) It does not prove that (ii) fails on all unit branches $n\ge2$; C5 covers one family only. The (ii) part of C5 is subsumed by a three-line observation about $b_1=1$; see below. Nothing here closes an open case of the conjecture.

Notation follows the report: $P=b_1\cdots b_{L-1}$ (round‑1 $P'$), $\varepsilon=(-1)^L$, $L\ge2$.

## Independent checks (all exact; scripts in `referee_v1/`)

Run from `referee_v1` with `py -X utf8 <script>`.

* `sym_check.py` (sympy). For $\varepsilon=\pm1$ separately, I solve (i) for $q$ as a rational function, with $ga=(al\,de-\varepsilon P)/be$. I work in $\mathbb Q(\omega)$ with $\omega^2=q\omega+q$. The script verifies:
  * $N(\eta)=1$;
  * the C1 identity $v_0^2=\varepsilon N(v_0)(1+\omega)^2\eta$, both coordinates;
  * both C2 norm formulas, and $\rho=al\Lambda/(gaK)=-N(v_0)/N(v_1)$;
  * the C3 identities $K=de\,\Phi_-/B$ and $al\,b=be(M+\varepsilon)/B$ for symbolic $A,B$;
  * for C5, symbolic in $m$: $\det=+P$, $E/P=q^2+3q+1$, $t=2be\,de/(P(q+2))$, (i) verified directly, the stated $\rho$, $t-(2m+3)=4m^2+12m+7$ and $q-t=2(m+1)$.

  All checks print `True`. This is a different certificate from the author's `certificate2.py`, which uses polynomial division. I also re-ran `certificate2.py`, `verify_family.py`, `family.py` and `family2.py`, and they agree.
* `corpus.py` loads all 96 rows of `r01/B-chain/bs_L*.txt`, all with $n\in\{2,3\}$. For each row it checks:
  * (i), the ordering and $N(\eta)=1$;
  * the C1 identity and both C2 formulas;
  * the exponent $n$, recomputed by powering $1+\omega$;
  * $a_0$ as the reduced denominator of round‑1's $al\,b\,c/(qK)$, computed independently of C3, which equals both the C3 rational and the file's $a_0$;
  * the $n=2$ closed forms of C3;
  * both C4 identities, with $T_{L-1}$ recomputed from the shortened prefix.

  There are 0 failures. Statistics: $a_0\ge b_1+4$ in 96/96 rows, with minimum $a_0-b_1=4$ at $(1,2,6,9,30;32)$. The rows with $u\le b_1(b_1+2)$ are exactly the four words listed in C6, with $a_0=5,6,14,135$. All 43 rows with $b_1=1$ have $1<\rho<4$ and $\rho\notin\mathbb Z$. The maximum gap is $h=107$ at $(2,2,3,9,9,9,9,1070;1177)$.
* `scan.py c7` is an independent divisor sieve with its own divisor generation; it does not import the author's code. It covers unordered $L=4$ prefixes in $\{1..8\}^3$ and reports 217 solutions: 216 units and one non-unit, $(8,3,1;21,36)$, with $X=13/3$, $Y=40/9$, trace $506/3$ and $a_0=20$. This matches C7 and `nonunit_scan.py`.
* `scan.py w 4 20` and `scan.py w 5 8` run an unrestricted sieve over all prefixes, ordered or not, within the box. Results:
  * $L=4$, $B=20$: 2942 solutions and 3 non-units.
  * $L=5$, $B=8$: 1850 solutions and 3 non-units.
  * No non-unit is ordered.

  One $L=4$ non-unit has **integral trace**: prefix $(8,12,2)$, $b_4=4$, $q=5$, with $X=322/3$, $Y=377/3$ and $\operatorname{Tr}\eta=843$. Since $D=45=3^2\cdot5$, $\mathbb Z[\omega]$ has index 3 in the maximal order. This $\eta$ is an algebraic integer of norm 1 outside $\mathbb Z[\omega]$ that satisfies (i) with $b_3\le b_4<q$; only the prefix is unordered. It supplies the witness missing from C1, consequence 3.
* I also re-ran the author's `check_u.py`, `a0_source.py`, `exceptions.py`, `rho_b1.py` and `gaps.py` from the repository root. Their outputs agree with the report.

## A trivial uniform exclusion that subsumes C5's (ii) step and C6's $b_1=1$ sublist

Suppose $b_1=1$ and $L\ge2$. Condition (ii) needs $1\le a\le b_1=1$, hence $a=1$ and $k\in\{2,3\}$. For $\sqrt2$, the digits begin $b_1=2\neq1$. For $\sqrt3$, $x_1=(\sqrt3+1)/2$ and $x_2=x_3=\sqrt3+1$, so the digits are $1,1,2,2,\dots$. That is the tail $q=2$ with $L=1$, so no word of length $L\ge2$ arises. **Hence every word with $b_1=1$ and $L\ge2$ fails (ii).** The report does not note this. As a result, the (ii) halves of C5 and C6 for $b_1=1$, i.e. 43 of the 96 corpus words, carry no information beyond this remark.

## Claim-by-claim

**C1 — minor.** The identity is correct for both parities, and I verified it independently.

The consequences:

* $\eta\in\mathbb Z[\omega]$ iff $N(v_0)\mid v_0^2$. This is correct because $(1+\omega)^2$ is a unit.
* $\eta\in\mathbb Z[\omega]$ iff $bP\mid2be\,de$ and $P\mid E$. This is correct.

Gaps and corrections:

1. The condition $P\mid E$ is redundant. If $Y\in\mathbb Z$, then $X$ is a rational root of the monic integer polynomial $X^2+qYX-(qY^2+1)$, so $X\in\mathbb Z$. Thus $\eta\in\mathbb Z[\omega]$ iff $Y\in\mathbb Z$. This equivalence is essentially the round‑1 C9 integrality remark of the round‑1 referee.
2. The parenthetical says that the recurrence $v_i=b_i(v_{i+1}+v_{i+2})$ gives $v_0$. That holds only with $b_0:=1$ (note $J=M_1$). With $b_0=a$ the recurrence gives $a v_0$.
3. "Trace integrality is strictly weaker" was asserted without a witness among (i)-solutions. The report's only non-unit has trace $506/3$. The referee example $(8,12,2,4;5)$ supplies a witness, in unordered form.

The new content is the explicit Hilbert‑90 representative $\eta=\varepsilon v_0^2/(N(v_0)(1+\omega)^2)$. It is correct and clean. As C8 admits, it does not advance the proof of round‑1 C9.

**C2 — accept.** I checked the expansion step by step. The numerator is $al^2b(E-2ga\,be)+2al\,be(al\,de-be\,ga)=\varepsilon P\,al\,\Lambda$. The formula for $N(v_1)$ follows from $\rho=al\Lambda/(gaK)$. The sign relation $\rho=-N(v_0)/N(v_1)$ holds because $v_0/v_1=\sqrt k/a$ is anti-invariant under conjugation. Symbolic and corpus checks pass. "Both are integers" is immediate, since $v_0,v_1\in\mathbb Z[\omega]$. The claim is modest but new.

**C3 — trivial_or_known.** Round‑1 B‑chain C4, which is accepted and listed in NB6, already gives the general branch formula $\sqrt\rho=(be/de)S(A_n+qB_n+\varepsilon)/(q(A_n+(q+2)B_n-\varepsilon))$. It also gives the four‑row table with the $n=2$ divisibilities $de\,c\,u\mid a\,be(q+2)$ for even $L$ and $(q+2)de\mid a\,be\,c$ for odd $L$. Multiplying by $a/\sqrt u$, with $S=c\sqrt u$, gives exactly C3's $j$. The bound $\sqrt\rho<2$ is immediate from $a\sqrt\rho<a+1$. The algebra is correct (verified), but the report presents it as new without citing round‑1 C4.

**C4 — accept.** I checked the derivation by hand: $be=r\,al'$, $de=r\,ga'$, $ga=de+de'$ and $P=P''r$.

* Even $L$: $de'\,b(q+2)=de(q+h(q+2))$. Using $\det T_{L-1}=-P''$, this gives $(q+2)(h+1)=2be'ga'/P''$.
* Odd $L$: $b\,ga=(q+1)de$ gives $de'b=de(h+1)$.

At $L=4$, $T_3$ gives $2be'ga'/P''=2(s+1)(m+1)$, which is the referee's identity. All 90 $n=2$ corpus words, of both parities and lengths 4–8, satisfy both identities. For $L=2$ the identity gives $(q+2)(h+1)=2$, which is impossible, consistent with no $L=2$ solutions. This is a correct, length-free generalisation. It does not by itself exclude anything.

**C5 — accept, with a caveat.** The symbolic verification is complete: branch $n=2$ ($\theta=P(q+2)$, $E=P(q^2+3q+1)$), ordering, and $\rho=(m+1)(2m+5)^2/((m+2)^2(m+3))$. The coprimality argument is correct. The genuinely new content is an **infinite ordered $n=2$ family at $L=6$**, in contrast to only two words at $L=4$. The "fails (ii)" half is a special case of the $b_1=1$ remark above, so it needs no denominator argument.

**C6 — accept (COMPUTED).** Every number reproduces exactly with independent code. The $b_1=1$ sublist is trivial by the remark above. The informative content is $a_0\ge b_1+4$ on the 53 words with $b_1\ge2$, including $(3,3,6,17,17,304;320)$ with $a_0=135$, and the unboundedness of $h$ (107 at $b_1=2$).

**C7 — accept (COMPUTED).** This is reproduced by an independent sieve: 217/216/1, $a_0=20$. "(ii)" is only a formal divisibility test for unordered words. The larger referee scans find no ordered non-unit in boxes $L=4$, $B\le20$ and $L=5$, $B\le8$.

**C8 — minor (DEAD END).** The failure statement is honest, and it is correct that nothing in the report derives $Y\in\mathbb Z$ from (ii). Corrections:

* The report says "the local analysis of round‑1 C10 already shows that (i) alone does not force $Y\in\mathbb Z$". The round‑1 referee judged C10 **wrong**. The correct support is the unordered example $(8,3,1,21;36)$ of round‑1 C9.
* "The denominator of $\eta$ is that of $Y$" is right, but for the reason in C1(1) above, not because of the two-condition form.
* The "ratio of norms vs divisibility" explanation is heuristic. As a dead end it is acceptable, but it is not a proof that no such implication exists.

**C9 — accept (DEAD END).** The description of Ref‑L4 is accurate: $n\ge3$ is excluded via $q-t<1$, and $n=2$ via $d=sH/U$ and the two words. The four words that escape round‑1 C7 are confirmed, as is $h=107$ with $b_1=2$, so $h$ is not bounded by $b_1$. The assessment that size alone does not extend Ref‑L4 is supported by the data.

## Summary of what survives

* New and correct: C1 (identity), C2, C4, and the C5 family.
* Known: C3.
* Computed and confirmed: C6, C7.
* Open: the non-unit case (round‑1 C9), and (ii) on unit branches $n\ge2$ for $L\ge5$.

A useful addition for future rounds: every word with $b_1=1$ fails (ii) trivially, so searches and families should assume $b_1\ge2$.

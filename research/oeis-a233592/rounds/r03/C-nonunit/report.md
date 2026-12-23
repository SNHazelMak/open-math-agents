# C-nonunit report (round r03) — non-unit eta and unit branches n ≥ 2

Status: FINAL for the claims below. Indexing is the B-chain indexing of `rounds/r01/B-chain/report.md`: the inner word is \(b_1\le\cdots\le b_L<q\), the tail starts at index \(N=L+1\), and upstream R1 already closes \(L\le 3\). Round-1 claims are cited as in that report (C1–C4 there) and as NB6. The referee result that every length-4 unit branch fails (ii) is cited as **Ref-L4** (`rounds/r01/B-chain/referee_v1.md`); it is not re-proved.

Scripts in this folder, run as `py -X utf8 <script>`:
- `certificate2.py` — exact polynomial certificate for C1.
- `family.py`, `family2.py` — symbolic closed form of the L=6 family.
- `verify_family.py` — independent exact check of the family for \(m=1,\ldots,40\) and of C1 on five words, including the unordered non-unit \((8,3,1,21)\).
- `check_u.py`, `a0_source.py`, `exceptions.py`, `gaps.py`, `rho_b1.py`, `nonunit_scan.py` — exact audits of the round-1 corpus.

## C1 (PROVED). Norm-one form, rewritten on \(v_0\)

Let \(L\ge 2\), \(T=JM_{b_1}\cdots M_{b_{L-1}}=\begin{pmatrix}al&be\\ga&de\end{pmatrix}\), \(P=b_1\cdots b_{L-1}\), \(\varepsilon=(-1)^L\), so \(al\,de-be\,ga=\varepsilon P\), and \(E=al\,de+be\,ga\). Put \(b=b_L\) and \(\theta=2\,be\,de/b\). Round-1 C2 (hypotheses \(L\ge 2\), \(be,de,b>0\), which hold here) says condition (i) is equivalent to \(N(\eta)=1\), where
\[
\eta=\frac{E-q\theta}{P}+\frac{\theta}{P}\,\omega,\qquad \omega=\frac{q+S}{2},\quad S=\sqrt{q(q+4)}.
\]
Define the integral element of the backward chain
\[
v_0=al\,b+(al\,b+be)\,\omega\in\mathbb Z[\omega].
\]
(It is the value at \(\omega\) of the first row of \(J M_{b_1}\cdots M_{b_L}\); the recurrence \(v_i=b_i(v_{i+1}+v_{i+2})\) with \(v_{L+1}=\omega\), \(v_{L+2}=1\) gives the same element.)

**Claim.** Under (i),
\[
\frac{v_0}{v_0'}=\varepsilon\,(1+\omega)^2\,\eta.
\]
Equivalently, since \(N(1+\omega)=1\),
\[
\eta=\frac{v_0^2}{N(v_0)\,\varepsilon\,(1+\omega)^2}.
\]

**Proof.** Write \(\alpha=al\,b\), \(\beta=al\,b+be\), so \(v_0=\alpha+\beta\omega\) and
\[
N(v_0)=\alpha^2+q\alpha\beta-q\beta^2=\alpha^2-q\,be\,(\alpha+be).
\]
Expanding \((1+\omega)^2\eta\) with the round-1 formulae \(X=(E-q\theta)/P\) and \(Y=\theta/P\) gives the coefficients
\begin{align*}
(1+\omega)^2\eta
&=\frac{(q+1)E+q\theta}{P}+\frac{(q+2)E+(q+1)\theta}{P}\,\omega.
\end{align*}
(The second coefficient is \((q+2)E+(q+1)\theta\), not \((q+2)E+\theta\); the two differ by \(q\theta\).) Clearing the denominator \(b\) in \(\theta=2\,be\,de/b\), the claimed equality \(v_0^2=N(v_0)\,\varepsilon\,(1+\omega)^2\eta\) is equivalent, after multiplying by \(P b\) and by \(be\) to clear the determinant substitution \(ga=(al\,de-\varepsilon P)/be\), to the vanishing of two polynomials \(d_c,d_w\in\mathbb Z[al,be,de,b,q,P,\varepsilon]\).

Let
\[
i_2=-2P\,al\,b^2\varepsilon+P\,b\,be\,\varepsilon\,q+2al^2 b^2 de-2al\,b\,be\,de\,q-2be^2 de\,q
\]
be the content of the cleared condition (i) after the same substitution (explicitly, the cleared (i) polynomial equals \(-2be^2 de\cdot i_2\)), and let
\[
n_f=-2P\,al\,b^2+P\,b\,be\,q+2al^2 b^2 de\,\varepsilon-2al\,b\,be\,de\,\varepsilon\,q-2be^2 de\,\varepsilon\,q.
\]
Exact division in \(\mathbb Q[al,be,de,b,q,P,\varepsilon]\) gives
\begin{align*}
d_c&=-be\bigl(al\,b(q+1)+be\,q\bigr)\,n_f,\\
d_w&=-be\bigl(al\,b(q+2)+be(q+1)\bigr)\,n_f,
\end{align*}
and \(n_f-\varepsilon\,i_2=(\varepsilon^2-1)(2P\,al\,b^2-P\,b\,be\,q)\). Thus \(\varepsilon^2=1\) and (i) (i.e. \(i_2=0\)) force \(n_f=0\), hence \(d_c=d_w=0\). Both sides of the claimed equality have norm \(1\), and the coefficient match fixes the sign \(\varepsilon\). The certificate is `certificate2.py` (exact division, no floating point). The identity was also checked by direct arithmetic in \(\mathbb Q(\omega)\) on \((1,1,4;6)\), \((8,8,15,50;52)\), \((8,12,15,20,42;43)\), the family word at \(m=40\), and the unordered non-unit \((8,3,1,21;36)\) (`verify_family.py`).

**Consequences, all under (i) and \(L\ge 2\).**
1. Since \(1+\omega\) is a unit of \(\mathbb Z[\omega]\) (round-1 C3(b), hypotheses \(q\ge 1\) and norm \(+1\), which hold), \(\eta\in\mathbb Z[\omega]\) if and only if \(N(v_0)\) divides \(v_0^2\) in \(\mathbb Z[\omega]\).
2. Equivalently, writing \(\eta=X+Y\omega\) on the basis \(\{1,\omega\}\), one has \(Y=\theta/P=2\,be\,de/(b P)\) and \(X=E/P-q Y\), so \(\eta\in\mathbb Z[\omega]\) if and only if \(b P\mid 2\,be\,de\) and \(P\mid E\). (If \(Y\in\mathbb Z\) and \(P\mid E\), then \(X\in\mathbb Z\).) Round-1 C3(b) then gives \(\eta=(1+\omega)^n\) for a unique \(n\ge 1\).
3. The trace test of round-1 C2 is strictly weaker: trace integrality makes \(\eta\) an algebraic integer of norm 1, but not necessarily an element of the order \(\mathbb Z[\omega]\). The non-unit case is precisely the failure of \(N(v_0)\mid v_0^2\).

## C2 (PROVED). Norms of \(v_0\) and \(v_1\)

Under (i) and \(L\ge 2\), with \(\mathrm{Lam}=al\,b+2\,be\) and \(K=ga\,b+2\,de\),
\[
N(v_0)=\frac{\varepsilon\,P\,q\,\mathrm{Lam}}{2\,ga},\qquad
N(v_1)=-\frac{\varepsilon\,P\,q\,K}{2\,al}.
\]
In particular both are integers, and \(\rho=k/a^2=-N(v_0)/N(v_1)\).

**Proof of the first formula.** Condition (i) is \(E+\theta=2\,al\,ga\,b/q\), so the positive integer \(\mathrm{Den}=Eb+2\,be\,de\) equals \(2\,al\,ga\,b^2/q\). Then
\[
N(v_0)=al^2 b^2-be(al\,b+be)\,q=b^2\frac{al^2\,\mathrm{Den}-2\,al\,ga\,be(al\,b+be)}{\mathrm{Den}}.
\]
The numerator is \(al^2 b(E-2\,ga\,be)+2\,al\,be(al\,de-be\,ga)\). Both parentheses equal \(\varepsilon P\), so the numerator is \(\varepsilon P\,al\,\mathrm{Lam}\). Substituting \(\mathrm{Den}\) yields the formula. The second formula is the first together with the round-1 identity \(\rho=al\,\mathrm{Lam}/(ga\,K)\) (report C1(c) and the \(K\,\mathrm{Lam}\) identity under (i)): \(\rho=-N(v_0)/N(v_1)\) because \(v_0/v_1=\sqrt\rho\) is purely imaginary under (i).

## C3 (PROVED). The denominator of a unit branch

On the unit branch \(\eta=(1+\omega)^n\), \(n\ge 1\), \(L\ge 2\), write \((1+\omega)^n=A_n+B_n\omega\), \(M_n=A_n+q B_n\), and
\[
\Phi_+=M_n+\varepsilon,\qquad \Phi_-=A_n+(q+2)B_n-\varepsilon.
\]
The branch relations \(E=P M_n\) and \(\theta=P B_n\) give \(2\,al\,de=P(M_n+\varepsilon)\) and \(b=2\,be\,de/(P B_n)\). Hence
\[
al\,b=\frac{be\,(M_n+\varepsilon)}{B_n}.
\]
The same recurrence that produced \(K\) in round-1 C4 gives \(K=de\,\Phi_-/B_n\). Round-1 C1 says the integer \(j\) of condition (ii) is \(j=a\,al\,b\,c/(q K)\), where \(D=q(q+4)=c^2 u\) with \(u\) squarefree. Substituting,
\[
j=\frac{a\,be\,c\,\Phi_+}{q\,de\,\Phi_-}.
\]
So (ii) requires this rational, multiplied by an integer \(a\) with \(1\le a\le b_1\), to be a positive integer, and \(k=j^2 u\) to satisfy \(a=\lfloor\sqrt k\rfloor\). A necessary condition, independent of the divisibility, is \(\sqrt\rho<1+1/a\le 2\): otherwise \(a\sqrt\rho\ge a+1\).

Specialising to \(n=2\), where \(A_2=q+1\), \(B_2=q+2\), \(M_2=q^2+3q+1\), gives the closed forms
\begin{align*}
L\text{ even }(\varepsilon=+1):&\quad
\Phi_+=(q+1)(q+2),\;\Phi_-=(q+1)(q+4),\;
j=\frac{a\,be\,(q+2)}{de\,c\,u},\\
L\text{ odd }(\varepsilon=-1):&\quad
\Phi_+=q(q+3),\;\Phi_-=(q+2)(q+3),\;
j=\frac{a\,be\,c}{de\,(q+2)}.
\end{align*}
(The even case uses \(c/(q(q+4))=1/(c u)\).) Thus (ii) on the second branch is exactly the divisibility
\[
\begin{aligned}
L\text{ even:}&\quad de\,c\,u\mid a\,be\,(q+2),\\
L\text{ odd:}&\quad de\,(q+2)\mid a\,be\,c,
\end{aligned}
\]
together with \(1\le a\le b_1\) and the floor condition. Hypotheses used: round-1 C1 and C3 on \(L\ge 2\), and \(c^2 u=q(q+4)\) with \(u\) squarefree.

## C4 (PROVED). The gap identity on the second branch

Let \(h=q-b\ge 1\), \(r=b_{L-1}\), \(P''=b_1\cdots b_{L-2}\), and let \((al',be',ga',de')\) be the entries of \(T_{L-1}\). On the branch \(n=2\),
\[
(q+2)(h+1)=\frac{2\,N}{P''}\in\mathbb Z,
\]
where \(N=be'\,ga'\) if \(L\) is even and \(N=al'\,de'\) if \(L\) is odd. In the even case one also has the companion
\[
q+h(q+2)=\frac{2\,al'\,de'}{P''}\in\mathbb Z.
\]
Since \(1\le h<q\), one has \(2\le h+1<q+2\), so \(q+2\) is a divisor of the prefix integer \(2N/P''\) strictly larger than its square root. This is the length-free form of the referee's identity \(z(q+2)=2(s+1)(m+1)\) at \(L=4\).

**Proof.** The matrix recursion \(T_L=T_{L-1}M_r\) gives \(be=r\,al'\), \(de=r\,ga'\), and \(ga=de+de'\). 

Even \(L\): \(2\,be\,ga=P\,q(q+3)\) and \(b=2\,be\,de/(P(q+2))\) give \(b\,ga(q+2)=q(q+3)\,de\). Substituting \(ga=de+de'\) and \(b=q-h\) produces \(de'\,b(q+2)=de\bigl(q+h(q+2)\bigr)\), hence \(q+h(q+2)=2\,be\,de'/P=2\,al'\,de'/P''\). Then
\[
(q+2)(h+1)=q+h(q+2)+2=\frac{2(al'\,de'+P'')}{P''}.
\]
Here \(L-1\) is odd, so \(\det T_{L-1}=-P''\), and \(al'\,de'+P''=be'\,ga'\). 

Odd \(L\): \(2\,be\,ga=P(q+1)(q+2)\) gives \(b\,ga=(q+1)\,de\). The same splitting yields \(de'\,b=de(h+1)\), hence \((h+1)(q+2)=2\,be\,de'/P=2\,al'\,de'/P''\).

Both quotients are integers because the left sides are integers. At \(L=4\) the even identities reduce to the referee's \(2U=q+h(q+2)\) and \(z(q+2)=2(s+1)(m+1)\).

## C5 (PROVED). An infinite \(n=2\) family fails (ii)

For every integer \(m\ge 1\) the ordered word
\[
\bigl(1,\,m,\,m,\,2m+3,\,2m+3,\,2(m+1)(2m+5)\bigr)
\]
with terminal digit \(q=4(m+1)(m+3)\) lies on the branch \(n=2\) and fails (ii).

**Proof.** Let the prefix be \((1,m,m,2m+3,2m+3)\) and write \(T\) for its matrix, \(P\) for the product of the prefix. Symbolic expansion (`family.py`, exact) gives
\[
\frac{E}{P}=16m^4+128m^3+364m^2+432m+181=q^2+3q+1
\]
at \(q=4(m+1)(m+3)\), and
\[
t:=\frac{2\,be\,de}{P(q+2)}=2(m+1)(2m+5).
\]
So \(\theta=P(q+2)\) and \(E=P(q^2+3q+1)\), which is the branch \(n=2\) (round-1 C3). Ordering: \(1\le m\le 2m+3\le t\) because \(t-(2m+3)=4m^2+12m+7>0\), and \(t<q\) because \(q-t=2(m+1)>0\). The round-1 even-\(L\) formula for \(n=2\) gives
\[
\rho=\frac{k}{a^2}=\frac{(m+1)(2m+5)^2}{(m+2)^2(m+3)}.
\]
Now \(\gcd(2m+5,m+2)=\gcd(1,m+2)=1\), \(\gcd(2m+5,m+3)=1\), and \(\gcd(m+1,m+2)=1\), so \((m+2)^2\) is coprime to the numerator. For \(m\ge 1\) one has \(m+2\ge 3\), hence the reduced denominator of \(\rho\) is at least \(9\). In particular \(\rho\notin\{2,3\}\).

Condition (ii) with leading digit \(b_1=1\) forces \(a=1\), hence \(k=\rho\), and \(1<\sqrt k<2\), hence \(k\in\{2,3\}\). Impossible. Therefore (ii) fails for every \(m\ge 1\).

The identities were rechecked by integer arithmetic for \(m=1,\ldots,40\) (`verify_family.py`). The case \(m=1\) is the round-1 word \((1,1,1,5,5,28)\) at \(q=32\); \(m=2\) is \((1,2,2,7,7,54)\) at \(q=60\).

This is an infinite family of ordered length-6 solutions of (i) on the non-distinguished branch, all excluded by (ii). It does not use Ref-L4.

## C6 (COMPUTED). The round-1 \(n\ge 2\) corpus fails (ii) by divisibility, not only by C7

The 96 ordered solutions with \(n\in\{2,3\}\) recorded in `rounds/r01/B-chain/bs_L*.txt` (bounds: \(L=4\) up to \(150\), \(L=5\) up to \(50\), \(L=6\) up to \(22\), \(L=7\) up to \(13\), \(L=8\) up to \(9\), on digits other than the last) were recomputed from the C3 formula. In every case the reduced denominator \(a_0\) of \(be\,c\,\Phi_+/(q\,de\,\Phi_-)\) equals the file's \(a_0\), and
\[
a_0\ge b_1+4\ge 5.
\]
So the divisibility half of (ii) already fails throughout this box; there is no (ii) hit. Four of the 96 have squarefree part \(u\le b_1(b_1+2)\), so round-1 C7 does **not** kill them:
\[
\begin{align*}
&(1,2,6,9,30),\ q=32,\ u=2,\ b_1=1,\\
&(1,1,1,5,5,28),\ q=32,\ u=2,\ b_1=1,\\
&(1,5,5,13,13,180),\ q=192,\ u=3,\ b_1=1,\\
&(3,3,6,17,17,304),\ q=320,\ u=5,\ b_1=3.
\end{align*}
\]
They are killed by \(a_0\in\{5,6,14,135\}\) respectively. Among all 43 solutions with \(b_1=1\), each has \(1<\rho<4\) and \(\rho\notin\mathbb Z\), so the \(a=1\) floor obstruction of C5 applies throughout that sublist, not only on the parametric family. The gap \(h=q-b_L\) is unbounded in the box (maximum \(107\)), so a uniform "\(h\) is tiny" argument cannot replace the divisibility.

Command: `py -X utf8 check_u.py`, `a0_source.py`, `exceptions.py`, `rho_b1.py`, `gaps.py`.

## C7 (COMPUTED). Non-units are rare, and the known one fails the (ii) divisibility

In the unordered box of L=4 prefixes with entries in \(\{1,\ldots,8\}\), excluding ordered prefixes, the divisor sieve found 217 solutions of (i). Of these, 216 have \(X,Y\in\mathbb Z\) (hence are unit branches, by round-1 C3(b)). The only non-unit is the round-1 example \((8,3,1,21)\) at \(q=36\), with \(Y=40/9\) and trace \(506/3\). Its divisibility constant is \(a_0=20>8\), so the divisibility half of (ii) fails. No non-unit in this box satisfies \(a_0\le b_1\).

Command: `py -X utf8 nonunit_scan.py`.

## C8 (DEAD END). Integer \(k\) does not, by itself, force the \(v_0\)-divisibility

The route suggested by the target — express \(\eta\) through \(U_N\in\mathbb Z[\sqrt k]\) and the unit \(1+\omega\), then read off integrality — produces C1, but stops there. Under (i) one has \(\eta=v_0^2/\bigl(N(v_0)\,\varepsilon(1+\omega)^2\bigr)\) with \(v_0\in\mathbb Z[\omega]\). Condition (ii) forces \(k=a^2\rho\) to be an integer with \(1\le a\le b_1\), and C2 says \(\rho=-N(v_0)/N(v_1)\). That constrains the **ratio** of the two norms, not the ideal-theoretic statement \(N(v_0)\mid v_0^2\) in \(\mathbb Z[\omega]\).

Concretely, the denominator of \(\eta\) is the denominator of \(Y=2\,be\,de/(b P)\) (C1, consequence 2), while (ii) is the divisibility \(q K\mid a\,al\,b\,c\). These are different rationals. No identity was found that makes the second imply the first, and the local analysis of round-1 C10 already shows that (i) alone does not force \(Y\in\mathbb Z\). The unordered witness \((8,3,1,21)\) has non-integral \(Y\) and also fails \(a_0\le b_1\), so it does not separate the two conditions. No ordered solution of (i) and (ii) with \(L\ge 4\) is known (round-1 D-compute: 515 solutions of (i), none of (ii); this round's corpus: same), so there is no numerical counterexample to the implication either.

What would close the non-unit case at every length is a proof that ordered (i) already forces \(Y\in\mathbb Z\) (round-1 C9). C1 reduces that conjecture to \(N(v_0)\mid v_0^2\), and shows that the archimedean ordering has to enter as a divisibility in \(\mathbb Z[\omega]\), not as a valuation of (i). That divisibility is not proved here.

## C9 (DEAD END). The length-4 referee argument does not bound \(n\ge 2\) at every length by size

Ref-L4 kills every unit branch at \(L=4\): \(n\ge 3\) by the inequality \(q-t<1\), and \(n=2\) by the auxiliary integer \(d=s H/U\) and a finite list of two words, both killed by \(u>(b_1+1)^2\). The gap identity C4 is the correct generalisation of the first algebraic step of that argument, but \(h=q-b_L\) is not bounded by \(b_1\) (C6: \(h=107\) occurs). Pure size, including round-1 C7, fails on the four words listed in C6. The remaining obstruction on those words is the denominator in C3, which is what C5 exploits for one infinite family. A uniform proof that this denominator always exceeds \(b_1\) was not found; the coprime kernel of \(a_0\) relative to the digits is often \(1\) (C6), so the excess is a multiplicity phenomenon, not a large external prime.

## What this does and does not close

- Does **not** prove round-1 C9 (ordered (i) \(\Rightarrow\eta\in\mathbb Z[\omega]\)).
- Does **not** prove that (ii) fails on every unit branch \(n\ge 2\). Ref-L4 still closes all unit branches at length 4, and C5 closes one infinite length-6 family on the branch \(n=2\).
- Does give the exact obstruction to \(\eta\in\mathbb Z[\omega]\): \(N(v_0)\) fails to divide \(v_0^2\) in \(\mathbb Z[\omega]\), equivalently \(b P\nmid 2\,be\,de\) or \(P\nmid E\). Any future proof that an integer radicand forces a unit branch has to establish that divisibility, not a trace congruence.

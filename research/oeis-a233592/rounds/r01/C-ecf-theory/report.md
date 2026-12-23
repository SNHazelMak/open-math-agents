# C-ecf-theory: Galois/Lagrange theory for Blazys (= ECF) expansions

Label C-ecf-theory. Target: a criterion, in the minimal polynomial / binary quadratic form of a quadratic irrational \(x>1\), for eventual constancy of its Blazys expansion, then apply it to \(\sqrt{k}\).

Ryde (Ark. Mat. 1 (1951) 409–420) is still unavailable here (the local PDF is an Incapsula block). The criterion below is reconstructed, not quoted. HKS 2002 is used only for the isomorphism ECF \(\leftrightarrow\) MNK and for the warning that not every quadratic is eventually periodic; no formula is taken from the garbled OCR.

Upstream facts used as black boxes (math.md §1, not re-proved): digits of an irrational \(>1\) are positive and non-decreasing, so eventual periodicity is eventual constancy; a constant tail equals \(q\) iff the complete quotient is \(\alpha_q\); preperiod \(\le 4\) implies preperiod \(\le 2\); \((q+4)/\gcd(q,4)\) squarefree is closed; square factors 9 and 25 are excluded. The good-case conclusion is re-proved below by the form calculus (C5), so that direction does not depend on `explicit_two`.

Indexing: \(x_0=\sqrt{k}\), \(b_i=\lfloor x_i\rfloor\), \(x_{i+1}=b_i/(x_i-b_i)\). Preperiod \(N\) means the tail starts at index \(N\). The claim is \(N\le 2\).

---

## C1. Reduced forms and the Blazys map — PROVED

### C1.1. Conjugates and the reduced cone

Let \(x>1\) be quadratic irrational, \(x'\) its conjugate, \(b=\lfloor x\rfloor\ge 1\), and \(x_+=b/(x-b)\). Then \(x_+>b\ge 1\), so digits are non-decreasing along every real orbit: \(0<\{x\}<1\) implies \(x_+>b\).

If \(-1<x'<0\), then
\[
x_+'=\frac{b}{x'-b}\in\bigl(-1,\,-b/(b+1)\bigr)\subset(-1,0).
\]
So the Blazys map preserves the classical reduced cone \(\{x>1:-1<x'<0\}\), and the image lands in the stricter cone \(x_+'<-b/(b+1)\).

For \(k=a^2+g\) nonsquare, \(1\le g\le 2a\), one has \(x_0'=-\sqrt{k}\notin(-1,0)\), but
\[
x_1=\frac{a(a+\sqrt{k})}{g},\qquad x_1'=\frac{a(a-\sqrt{k})}{g},
\]
and \(-1<x_1'<0\), \(x_1>1\). Thus every \(x_i\) with \(i\ge 1\) is reduced. (Check: \(x_1'<0\) is immediate; \(x_1'>-1\) is \(a(\sqrt{k}-a)<g=(\sqrt{k}-a)(\sqrt{k}+a)\), i.e. \(a<\sqrt{k}+a\).)

### C1.2. Dictionary with positive triples

A reduced quadratic has a unique primitive equation \(A x^2-B x-C=0\) with \(A,B,C>0\), \(\gcd(A,B,C)=1\), and
\[
x=\frac{B+\sqrt{B^2+4AC}}{2A},\qquad \Delta=B^2+4AC.
\]
(The product of roots is \(-C/A<0\), so exactly one root is positive; \(\Delta\equiv 0\) or \(1\pmod{4}\) because \(\Delta\equiv B^2\pmod{4}\).)

Reducedness is equivalent to the strict triangle inequalities
\[
A<B+C,\qquad C<A+B.
\]
Indeed \(x'<0\) is automatic for \(A,C>0\); \(x>1\) iff \(A<B+C\); \(x'>-1\) iff \(C<A+B\). (Square both sides in the non-automatic cases; the boundary equalities are rational and do not occur for irrationals.)

Conversely every such triple gives a reduced quadratic. So reduced quadratics are primitive positive integer triples satisfying the triangle inequalities.

Trace and norm: \(\tau=x+x'=B/A\), \(\nu=-xx'=C/A\), and
\[
\rho:=\tau/\nu=B/C
\]
is the unique rational with \(N(\rho x+1)=1\). (If \(N(rx+1)=1\) then \(r(r\,xx'+x+x')=0\), so \(r=0\) or \(r=\tau/\nu\).)

The fixed point of digit \(q\ge 1\) is \(\alpha_q=(q+S)/2\), \(S=\sqrt{q(q+4)}\), equation \(x^2-qx-q=0\), form \((1,q,q)\), \(\rho=1\). It is reduced. Its conjugate is \(\alpha_q'=-q/\alpha_q\in(-1,0)\).

### C1.3. Forward dynamics

With digit \(w=\lfloor x\rfloor\),
\begin{align*}
A_1&=C+Bw-Aw^2,\\
B_1&=w(2Aw-B),\\
C_1&=Aw^2,
\end{align*}
all positive, and if \(e=\gcd(A_1,B_1,C_1)\) then the primitive image form is \((A_1,B_1,C_1)/e\), with
\[
\Delta_+=(w/e)^2\Delta.
\]
(Positivity: \(A_1=-A(w-x)(w-x')\) and \((w-x)<0<(w-x')\); \(B_1\) has the sign of \(2Aw-B=A((w-x)+(w-x'))>0\) because \(w-x'>w\ge 1>|w-x|\). The discriminant identity is the direct expansion recorded in the prompt.)

The multiplier ring of the lattice \(L=\mathbb{Z}+\mathbb{Z}x\) is the order of discriminant \(\Delta\),
\[
\mathcal{O}_L=\mathbb{Z}\bigl[(B+\sqrt{\Delta})/2\bigr]=\mathbb{Z}[Ax].
\]
Proof: \(\beta=u+vx\) multiplies \(L\) into itself iff \(u,v\in\mathbb{Z}\) and \(A\mid vB\), \(A\mid vC\); \(\gcd(A,B,C)=1\) forces \(A\mid v\). Thus along an orbit the field \(\mathbb{Q}(\sqrt{\Delta})\) is fixed and the conductor is multiplied by the positive rational \(w/e\).

### C1.4. Norm-one element

\(\theta=-x/x'\) has \(N(\theta)=1\) and \(\theta>1\) (because \(x>1>|x'|\)). Explicitly
\[
\theta=\frac{B^2+2AC+B\sqrt{\Delta}}{2AC},
\]
and \(\theta\) is an algebraic integer iff \(AC\mid B^2\). At a tail, \(\theta_N=1+\alpha_q\), a unit of norm \(1\) in \(\mathbb{Z}[\alpha_q]\). For \(\sqrt{k}\),
\[
\theta_1=\frac{\sqrt{k}+a}{\sqrt{k}-a}.
\]
One has \(\rho=2\) if and only if \(\theta=1+2x\), if and only if \(x'=-x/(1+2x)\), if and only if \(|x'|<1/2\).

### C1.5. Lattices

\(L_{i+1}=\mathbb{Z}+\mathbb{Z}x_{i+1}\) is homothetic to the index-\(b_i\) sublattice \(b_i\mathbb{Z}+\mathbb{Z}x_i\subset L_i\), by the factor \(b_i/x_{i+1}\in\mathbb{Q}(x_i)\):
\[
b_i\mathbb{Z}+\mathbb{Z}x_i=(b_i/x_{i+1})\,L_{i+1}.
\]
The homothety is by a field element, but the sublattice step is not, so the ideal class in a fixed order is not an invariant of the Blazys map. This is why a class-group obstruction does not replace the conductor obstruction of math.md §2(e). For \(\sqrt{k}\) one starts at the principal lattice \(\mathbb{Z}[\sqrt{k}]\); once eventual periodicity is assumed, the conjecture is the conductor divisibility already recorded in math.md §2(e). That reformulation is not re-proved here.

### C1.6. Galois analogue — strictly weaker than the classical theorem

A reduced quadratic has **purely periodic** Blazys expansion if and only if it equals \(\alpha_q\) for some \(q\ge 1\), if and only if its primitive form is \((1,q,q)\).

Proof: digits are non-decreasing, so a periodic expansion is constant, hence the state is a fixed point of its own digit, hence \(x^2-qx-q=0\) with \(q=\lfloor x\rfloor\), hence \(x=\alpha_q\). The converse is the fixed-point calculation: the image of \((1,q,q)\) under digit \(q\) is again \((1,q,q)\).

Unlike Galois' theorem, reducedness does **not** imply pure periodicity. The only purely periodic states are the fixed points.

### C1.7. Inverse branches (reconstructed Ryde criterion)

The inverse branch of digit \(U\ge 1\) is \(I_U(y)=U(y+1)/y\). It sends a reduced \(y\) to a reduced \(x\) with \(\lfloor x\rfloor=U\) if and only if
\[
1\le U<\frac{-y'}{1+y'}\qquad\bigl(\text{equivalently }y'<-U/(U+1)\bigr)
\]
and \(U<y\) (the floor condition). For every proper preimage of \(\alpha_q\) the floor bound is implied by the conjugate bound (C2.2).

A reduced quadratic has eventually constant Blazys expansion with terminal digit \(q\) if and only if it lies in the backward tree of \(\alpha_q\) under these branches. That is the criterion in form language: eventual constancy is membership in \(\bigcup_q I^*(\alpha_q)\), not a condition on the fundamental discriminant alone. Every real quadratic field arises as \(\mathbb{Q}(\alpha_q)\) for some \(q\), because a solution of \(X^2-dY^2=1\) yields \((q+2)^2-d(2Y)^2=4\). So the Lagrange failure is not a field obstruction. The criterion is necessary and sufficient, but it is a membership criterion, not a closed local inequality on \((A,B,C)\) alone.

---

## C2. The backward tree of \(\alpha_q\) — PROVED

### C2.1. One-step preimages

For each integer \(t\) with \(1\le t\le q\), the number \((t/q)\alpha_q\) is reduced, has floor \(t\), and maps to \(\alpha_q\). Its primitive form is
\[
\bigl(q,\,qt,\,t^2\bigr)\big/\gcd(q,t^2),
\]
and \(\rho=q/t\). In particular \(\rho=2\) if and only if \(q=2t\), in which case the state is \(\alpha_q/2\).

Proof of the form: \(x=(t/q)\alpha_q\) gives \(q x^2-q t x-t^2=0\) after clearing \(\alpha^2=q(\alpha+1)\); divide by \(\gcd(q,t^2)\). Floor: \(\alpha_q\in(q,q+1)\), so \(t\le (t/q)\alpha_q<t+1\). Reducedness: \(|x'|=t/\alpha_q<1\). The case \(t=q\) is the fixed point itself. If the tail starts at the first time the state equals \(\alpha_q\), the incoming digit satisfies \(t\le q-1\).

### C2.2. Two-step geometry

Let \(h=q-t\) and \(1\le U\le t\le q-1\). The two-step preimage is
\[
x=(U/t)(\alpha_q-h),
\]
with
\begin{align*}
\tau&=(U/t)(2t-q),\\
\nu&=(U/t)^2\bigl(q(t+1)-t^2\bigr),\\
\rho&=\frac{t(2t-q)}{U\bigl(q(t+1)-t^2\bigr)}.
\end{align*}
(The identity \(x_{N-2}=(U/t)(\alpha-h)\) is the calculation in math.md §2(b), re-checked: \(1/\alpha=(\alpha-q)/q\), so \(Uq/(t\alpha)=(U/t)(\alpha-q)\).) The denominator \(q(t+1)-t^2\) is positive for \(1\le t\le q\). Hence \(\rho>0\) if and only if \(t>q/2\).

One has \(-1<x'<0\) and \(\lfloor x\rfloor=U\) if and only if \(t>\alpha_q/2\) and
\[
1\le U<\frac{2t}{S+q-2t}=\frac{t}{\alpha_q-t}.
\]
Since \((S-q)/2<1\), the inequality \(t>\alpha_q/2\) is exactly \(t>q/2\) for integer \(t\). And for \(t\le q-1\),
\[
\frac{2t}{S+q-2t}<t,
\]
so \(U\le t\) is redundant and in fact \(U<t\): the digit strictly increases on the step before the tail. (Compare \(2t/(S+q-2t)<t\) with \(t<\alpha_q-1\), which holds because \(\alpha_q-1>q-1\).)

### C2.3. No rho = 2 at distance 2

**Theorem.** No reduced quadratic at Blazys distance 2 from any \(\alpha_q\) has \(\rho=2\).

Proof. A distance-2 state has the shape of C2.2 with \(t>q/2\) and \(U\ge 1\) an integer. Set \(z=2t-q\ge 1\) and \(t=(q+z)/2\) (same parity, so \(t\in\mathbb{Z}\)). The value of \(U\) that would force \(\rho=2\) is
\[
U=\frac{z(q+z)}{q(q+4)-z^2}.
\]
(Substitute \(t=(q+z)/2\) into C2.2 and clear the factor \(U\) from \(\rho=2\).) Set \(a=(q-z)/2\ge 1\) (because \(z\le q-2\)) and \(b=(q+z)/2=t>a\). Then
\[
2U=\frac{b(b-a)}{ab+a+b}.
\]
So if \(U\) is a positive integer, \(V:=2U\) is a positive integer satisfying
\[
b(b-a)=V(ab+a+b)=V\bigl((a+1)(b+1)-1\bigr),
\]
hence \(a=b(b-V)/((V+1)b+V)\). In particular \(b>V\) (else \(a\le 0\)) and, reducing modulo \(b\), \(b\mid aV\).

Let \(\delta=\gcd(a,b)\), \(a=\delta a_1\), \(b=\delta b_1\), \(\gcd(a_1,b_1)=1\). Then \(b_1\mid V\). Write \(V=b_1 V_1\) with \(V_1\ge 1\). Substituting and cancelling \(b_1\) yields
\[
a_1\bigl((V+1)\delta+V_1\bigr)=b_1(\delta-V_1).
\]
The left side is positive, so \(\delta>V_1\). Expanding \(V=b_1 V_1\) and rearranging gives
\[
\delta\bigl(a_1 b_1 V_1+a_1-b_1\bigr)+V_1(a_1+b_1)=0.
\]
The second summand is positive, so the parenthesis is negative:
\[
a_1(b_1 V_1+1)<b_1,\qquad a_1<\frac{b_1}{b_1 V_1+1}\le\frac{b_1}{b_1+1}<1.
\]
But \(a_1\ge 1\). Contradiction. Therefore \(U\) is never a positive integer, and no distance-2 state has \(\rho=2\).

(The same algebra shows \(b(b-a)/(ab+a+b)\) is never a positive integer for integers \(b>a\ge 1\).)

### C2.4. Consequence for \(\sqrt{k}\)

Every \(x_1\) has \(\rho=2\) (C3.1). If the tail started at index \(N=3\), then \(x_1\) would be a distance-2 preimage of \(\alpha_q\) with \(\rho=2\), contradicting C2.3. So **no nonsquare \(k\) has least preperiod exactly 3**. This is the length-3 case of upstream `four_to_two`, by a different argument (rho, not the trace rigidity of SykoraFour). It does not remove the need for `four_to_two` at length 4.

---

## C3. The sqrt(k) orbit and rho = 2 — PROVED

### C3.1. The first reduced state

For \(k=a^2+g\), \(d=\gcd(a^2,g)\),
\[
x_1=\frac{a(a+\sqrt{k})}{g}
\]
has primitive form
\[
(A,B,C)=\Bigl(\frac{g}{d},\,\frac{2a^2}{d},\,\frac{a^2}{d}\Bigr),
\]
with \(\gcd(A,C)=1\), \(\rho=B/C=2\), \(\tau=2a^2/g\), \(\nu=a^2/g\). (Clear \(g x^2-2a^2 x-a^2=0\) by \(d=\gcd(g,a^2)\); the quotient is primitive because \(\gcd(g/d,a^2/d)=1\).) Discriminant \(\Delta_1=4a^2 k/d^2\).

Equivalently, \(\rho=2\) iff \(\theta=1+2x\). For this state, \(\theta_1=(\sqrt{k}+a)/(\sqrt{k}-a)=1+2x_1\), and \(N(2x_1+1)=1\) holds for every nonsquare \(k\).

### C3.2. Conjugate intervals

Let \(y_i=-x_i'\). Then \(y_1=a/(a+\sqrt{k})\in(0,1/2)\), and \(y_{i+1}=b_i/(b_i+y_i)\). If \(y\in(0,1)\) and \(b\ge 1\), then \(y_+=b/(b+y)\in(b/(b+1),1)\). Starting from \(y_1\in(0,1/2)\) one gets \(y_2>b_1/(b_1+1/2)\ge 2/3>1/2\). If \(y\in(1/2,1)\) and \(b\ge 1\), then \(b>y\), so \(y_+\in(1/2,1)\). Thus
\[
y_1\in(0,1/2),\qquad y_i\in(1/2,1)\text{ for all }i\ge 2.
\]
Hence \(\rho_i=1/y_i-1/x_i<1/y_i<2\) for \(i\ge 2\), while \(\rho_1=2\). In particular the only rho-equals-2 state on a \(\sqrt{k}\) orbit is \(x_1\). (The interval statement is the one marked unrefereed in math.md §2; the short proof above is self-contained. It does not by itself bound the preperiod — that dead end is respected.)

### C3.3. One-step hitting criterion

A reduced form \((A,B,C)\) maps under its own floor \(w\) to a tail \((1,q,q)\) if and only if \(B=Aw\) (i.e. \(\tau=w\)) and \(C\mid w^2\), in which case \(q=Aw^2/C\).

Proof: the raw image is \((C,Aw^2,Aw^2)\) precisely when \(B=Aw\), and the content is \(C\) precisely when \(C\mid Aw^2\). Primitivity and \(\gcd(A,C)=1\) (which follows from \(B=Aw\) and \(\gcd(A,B,C)=1\)) reduce \(C\mid Aw^2\) to \(C\mid w^2\).

Specialising to \(\rho=2\), so \(B=2C\) and \(\tau=2C/A\): the next state is a tail if and only if \(\tau\) is an integer equal to \(w\) and \(C\mid w^2\). If \(\tau\) is an integer, then
\[
x-\tau=\frac{\sqrt{C}}{\sqrt{A+C}+\sqrt{C}}<\frac12,
\]
so \(\tau<x<\tau+1/2\) and \(w=\tau\). And \(\gcd(A,C)=1\) plus \(A\mid 2C\) forces \(A\mid 2\). Conversely if \(A\in\{1,2\}\), then \(\tau=2C/A\in\mathbb{Z}\), \(w=\tau\), and \(C\mid w^2\), with
\[
q=\frac{4C}{A}=\begin{cases}4C&A=1,\\2C&A=2.\end{cases}
\]
In both cases \(q=2w\).

### C3.4. Good case \(\iff A\mid 2\), and the tail starts at index 2

For the form of \(x_1\), \(A=g/d\) and \(C=a^2/d\) with \(d=\gcd(a^2,g)\). Then \(A\mid 2\) if and only if \(g\mid 2a^2\).

- If \(A\mid 2\), then \(A\mid 2C\), so \(g/d\mid 2a^2/d\), so \(g\mid 2a^2\).
- If \(g\mid 2a^2\), then \(A\mid 2C\). With \(\gcd(A,C)=1\) one gets \(A\mid 2\).

Combined with C3.3: if \(g\mid 2a^2\), the form of \(x_1\) maps to \(\alpha_q\) with \(q=2b_1\), so \(b_i=q\) for all \(i\ge 2\). This is the good case, proved from the form calculus (upstream `explicit_two` is not used).

Conversely, if the expansion is eventually constant and \(N\le 2\), then either the tail already contains index 1, in which case \(x_1=\alpha_q\) has form \((1,q,q)\) so \(A=1\), or \(N=2\) and \(x_1\) is a one-step preimage with \(\rho=2\), hence \(q=2b_1\) and \(A\mid 2\) by C2.1 and C3.3. So under eventual periodicity, the conclusion \(N\le 2\) is equivalent to \(A\mid 2\), i.e. to the good case.

**Reformulation of the conjecture.** If \(\sqrt{k}\) is eventually periodic, then the primitive form of \(x_1\) lies at distance 1 in the backward tree of \(\alpha_q\) (equivalently \(A\mid 2\)). The open half is: a form \((A,2C,C)\) with \(A\ge 3\) and \(\gcd(A,C)=1\) that arises as \(x_1\) of an integer radicand never lies in the backward tree.

---

## C4. Embedding obstruction — PROVED

### C4.1. Which rho = 2 forms arise from an integer radicand

Let \((A,2C,C)\) be primitive, so \(\gcd(A,C)=1\) and \(X:=\tau/2=C/A\) is in lowest terms. This is \(x_1\) for \(k=a^2+g\) nonsquare with \(1\le g\le 2a\) if and only if there is a positive integer \(a\le 2C/A\) with \(C\mid a^2\). Then \(d=a^2/C\), \(g=Ad\), \(k=a^2(A+C)/C\).

Necessity is C3.1. Sufficiency of the inequality: \(g=Aa^2/C\le 2a\) is exactly \(a\le 2C/A\), and \(k\) is a positive integer. (We do not claim every such pair produces an eventually periodic expansion — only that every integer-radicand state \(x_1\) arises this way, and that a form failing the inequality is not an \(x_1\).)

### C4.2. The inequality \(A^2\le 4C\)

If such an \(a\) exists, write \(a^2=Ct\) with \(t\ge 1\). Then \(Ct\le 4C^2/A^2\), so \(A^2 t\le 4C\), hence
\[
A^2\le 4C.
\]
Equivalently, writing \(C=s m_1^2\) with \(s\) squarefree (so the least \(m>0\) with \(C\mid m^2\) is \(m=s m_1\)), embedding requires \(A\le 2m_1\). Thus embedding is impossible whenever \(A>2m_1\), and in particular whenever \(A^2>4C\).

### C4.3. Necessary condition for a counterexample

Suppose \(\sqrt{k}\) is eventually periodic with least tail index \(N\ge 3\) and terminal digit \(q\). Then:

1. \(x_1\) has primitive form \((A,2C,C)\) with \(A\ge 3\), \(\gcd(A,C)=1\), and \(C\mid a^2\) for \(a=\lfloor\sqrt{k}\rfloor\le 2C/A\). In particular \(A^2\le 4C\).
2. This form lies at distance \(N-1\ge 2\) in the backward tree of \(\alpha_q\).
3. Distance exactly 2 is impossible (C2.3), so \(N\ne 3\). Upstream already has \(N\le 4\Rightarrow N\le 2\), so any counterexample has \(N\ge 5\), i.e. distance \(\ge 4\). The new information is the inequality \(A^2\le 4C\) and the identification of the state as a rho-equals-2 node of the backward tree.
4. \(\tau=2C/A\) is not an integer (C3.3), and the first digit \(b_1\) satisfies \(\tau<x_1<\tau+1/2\), so \(b_1\in\{\lfloor\tau\rfloor,\lfloor\tau\rfloor+1\}\), and \(b_1=\lfloor\tau\rfloor+1\) only if \(\{\tau\}>1/2\).

Any search for a counterexample may therefore be restricted to rho-equals-2 nodes of the backward tree with \(A\ge 3\) and \(A^2\le 4C\), then tested for \(C\mid a^2\) with \(a\le 2C/A\).

---

## C5. An infinite family of eventually periodic rho = 2 quadratics that do not come from integer radicands — PROVED

This is the family noted computationally in math.md §2(c). The proof below is complete and does not depend on that computation.

**Theorem.** For each integer \(m\ge 1\) let \(q=4m+2\) and let \(x\) be the reduced quadratic with primitive form \((6m+1,\,4m+6,\,2m+3)\). Then the Blazys digits of \(x\) are
\[
1,\; m,\; 4m,\; q,\; q,\; q,\;\ldots
\]
so \(x\) is eventually constant, with reduced preperiod 3 and \(\rho(x)=2\). No such \(x\) is \(x_1\) for a nonsquare integer radicand.

Proof. \(\rho=(4m+6)/(2m+3)=2\). And \(\gcd(6m+1,2m+3)=\gcd(8,2m+3)=1\) because \(6m+1=3(2m+3)-8\) and \(2m+3\) is odd. Triangle: \(6m+1<3(2m+3)\). So the form is a legal reduced rho-equals-2 state.

Write \(D_m=(2m+1)(2m+3)\). Then
\[
x=\frac{2m+3+2\sqrt{D_m}}{6m+1}.
\]
The inequalities \(2m-1<\sqrt{D_m}<2m+5\) (both strict for \(m\ge 1\); square them) give \(1<x<2\), so the first digit is \(1\). The image form is \((8,\,4(2m-1),\,6m+1)\), primitive because \(6m+1\) is odd and coprime to \(2\). Its positive root is
\[
y=\frac{2m-1+\sqrt{D_m}}{4},
\]
and \(2m+1<\sqrt{D_m}<2m+5\) gives \(m<y<m+1\), so the second digit is \(m\). The image of that step is the primitive form
\[
(2m+1,\,4m(2m+1),\,8m^2).
\]
This is exactly the one-step preimage form of \(\alpha_q\) with digit \(t=4m\): C2.1 gives
\[
(q,qt,t^2)/\gcd(q,t^2)=(4m+2,\,16m(2m+1),\,16m^2)/2=(2m+1,\,4m(2m+1),\,8m^2).
\]
Hence the third digit is \(4m\) and the next state is \(\alpha_q\), which is fixed by digit \(q\).

Embedding: \(X=C/A=(2m+3)/(6m+1)\). For \(m\ge 1\), \(2X=2(2m+3)/(6m+1)<2\), so the only possible \(a\) is \(a=1\). But the numerator \(2m+3\ge 5\) does not divide \(1\). By C4.1, \(x\) is not \(x_1\) of any integer radicand.

So rho equals 2 and eventual constancy do **not** force the good case. The integer-radicand inequality \(a\le 2C/A\) with \(C\mid a^2\) is essential. This is why a purely field-theoretic or unit-theoretic criterion (theta a pullback of \(1+\alpha\)) is not enough for Sykora's conjecture: the same rho-equals-2 pullbacks exist in abundance and are eventually periodic, but their trace denominators are too large to be \(a^2/g\).

(The word \((1,m,4m)\) with \(q=4m+2\) is exactly the family in math.md §2(c). Word length in that note counts reduced digits before the tail, so this is length 3, distance 3, tail index 4 if it came from a \(\sqrt{k}\) — which it never does.)

---

## C6. Computations — COMPUTED

Scripts (exact integer arithmetic) live in this directory. Commands:

```text
py -X utf8 rho_depth.py 500
py -X utf8 rho2_den.py 3000
py -X utf8 rho2_forms.py 40 4
py -X utf8 exc_scan.py 80 4
py -X utf8 exc_scan.py 36 6
py -X utf8 gap_scan.py 60 4
py -X utf8 min_ratio.py 100 3
py -X utf8 c7_probe.py
```

### C6.1. Depth 2

For all \(q\le 500\), no distance-2 state has \(\rho\in\{1,2\}\). For all \(q\le 3000\) and all admissible \(z\), the candidate \(U=z(q+z)/(q(q+4)-z^2)\) has reduced denominator at least 3 (minimum 3, at \(q=5,z=3\)). This is consistent with C2.3 and was the check that found the identity used in the proof; the proof does not depend on the scan.

### C6.2. Embedding slack in the backward tree

Every rho-equals-2 node at distance \(\ge 2\) found in the verified backward tree fails C4.1. Ranges:

- \(q\le 80\), distance \(\le 4\): 54 deep nodes, the only one with \(A^2\le 4C\) is \((A,C)=(4,5)\) at \(q=16\), distance 3, forward digits \(2,2,12,16,16,\ldots\). Here the least \(m\) with \(5\mid m^2\) is \(m=5>2\ge\lfloor 2C/A\rfloor\), so it does not embed.
- \(q\le 60\), distance \(\le 4\): no node embeds (maximum slack \(2C/(Am)=4/7<1\), at form \((7,8,4)\), \(q=18\), distance 4).
- \(q\le 100\), distance \(\le 3\): 58 deep nodes, minimum \(A^2/(4C)\) is \(0.8\) at \((4,5)\); the next is \(1.76>1\).

No embedding success at distance \(\ge 2\) was found. This is evidence, not a proof, that \(A^2\le 4C\) never holds for a rho-equals-2 node except \((4,5)\), which itself fails embedding. If that uniqueness were proved, C4.2 would finish the conjecture.

### C6.3. The c = 7 terminal family does not escape in two steps

For \(q=49t-4\) with \(u=t(49t-4)\) squarefree and \(7\nmid u\) (so \(c=7\)), the six candidates \(k=j^2 u\), \(j=1,\ldots,6\), were expanded exactly. Most exceed \(q\) within 4 digits, but \(q=1417\), \(j=1\), \(k=41093\) has digits
\[
202,282,320,582,682,924,1527
\]
and only the seventh digit exceeds \(q=1417\). A uniform 2-step escape in the style of upstream R2 does not hold for the prime 7. The orbit does escape; this is not a counterexample. It only kills the hope of copying the 9-and-25 argument verbatim. Recorded as a dead end for that route.

---

## C7. What was not proved

- The full conjecture. The open half is: no rho-equals-2 form with \(A\ge 3\) that embeds (C4.1) lies in the backward tree. C4.3 is the necessary condition; C6.2 is the computational support.
- Uniqueness of the exception \((A,C)=(4,5)\) to \(A^2\le 4C\). The scans are compatible with uniqueness but only cover bounded distance and bounded \(q\).
- A conductor bound on the preperiod in terms of \(k\). Conductor is multiplied by \(w/e\), and \(e=w\) occurs off the tail (math.md dead end). So conductor growth does not by itself cap the preperiod.
- Ryde's original two-page criterion, as a local inequality. C1.7 is the reconstructed membership criterion.
- Exclusion of the square factor 49, or of any new arithmetic progression of \(q\). C6.3 explains why the R2 template does not drop out of the form theory in two lines.

---

## Claim index

| id | status | statement |
|----|--------|-----------|
| C1 | PROVED | Reduced-cone preservation, form dictionary, dynamics, order of \(\mathbb{Z}+\mathbb{Z}x\), homothety of lattices, \(\theta=-x/x'\). |
| C2 | PROVED | Galois analogue: purely periodic iff form \((1,q,q)\). Reducedness is not sufficient. |
| C3 | PROVED | One-step preimage forms; two-step rho formula; digit before the tail is \(>q/2\) and the digit before that is strictly smaller. |
| C4 | PROVED | No distance-2 state has \(\rho=2\). Hence no \(\sqrt{k}\) has least preperiod exactly 3. |
| C5 | PROVED | For \(x_1\), \(A\mid 2\) iff \(g\mid 2a^2\) iff the next state is \(\alpha_{2b_1}\). Good case implies the conjecture. |
| C6 | PROVED | A counterexample would require a rho-equals-2 node at distance \(\ge 4\) with \(A\ge 3\), \(\gcd(A,C)=1\) and \(A^2\le 4C\), and \(C\mid a^2\) for some \(a\le 2C/A\). |
| C7 | PROVED | The family \((6m+1,4m+6,2m+3)\) is eventually constant (digits \(1,m,4m,4m+2,\ldots\)) with \(\rho=2\), and never arises as \(x_1\) of an integer radicand. |
| C8 | COMPUTED | In the verified backward tree the only rho-equals-2 node with \(A^2\le 4C\) in the scanned range is \((4,5)\), which fails embedding. No embedded deep node was found. |
| C9 | DEAD END | A uniform two-step escape for the terminal square factor 49 fails: \(q=1417\), \(j=1\), \(k=41093\) stays at most \(q\) for six digits. |

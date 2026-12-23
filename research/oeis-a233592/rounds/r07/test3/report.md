# r07 test3 — H4: folded-word complementary factors (deep test)

Status legend: PROVED (complete proof written here), COMPUTED (exact integer computation, script named),
CONJECTURED, DEAD_END. Nothing here is Lean-checked.

## 0. Setup and indexing

Orbit of $\sqrt k$, $k=a^2+g$, $a=\lfloor\sqrt k\rfloor$, $1\le g\le 2a$, digits $b_0=a,b_1,\dots$.
A least tail at index $N=L+1$: $b_{L+1}=b_{L+2}=\dots=q$, $b_L=t<q$. Word: $b_1\le\dots\le b_n$ with
$n=L-1$, then $t=b_L\ge b_n$. (So H4's $L$ is Mapika's word length; $L\ge5\iff N\ge6$; $N\le5$ is NB21.)

$$M_w=\begin{pmatrix}w&w\\1&0\end{pmatrix}=\operatorname{diag}(w,1)K,\quad K=\begin{pmatrix}1&1\\1&0\end{pmatrix},\qquad
\begin{pmatrix}A&B\\C&D\end{pmatrix}=\begin{pmatrix}1&0\\1&1\end{pmatrix}M_{b_1}\cdots M_{b_n},$$
$P=b_1\cdots b_n$, $E=AD+BC$, $W=tE+2BD$, $F=tA+2B$, $G=tC+2D$.
$I=\gcd(A,C)$, $J=\gcd(F,G)$, $(b,d)=(A,C)/I$, $(f,g)=(F,G)/J$, $R=\gcd(b,g)$, $T=\gcd(d,f)$,
$X=b/R$, $Y=d/T$, $U=f/T$, $V=g/R$. (Inside this report $g$ denotes $G/J$ only when written next to $f$;
the radicand gap is written $k-a^2$.)

A *rational terminal word* is any nondecreasing $(b_1,\dots,b_n;t)$ with $q:=2t^2AC/W\in\mathbb Z$ and $q>t$.
Script `fold.py` enumerates all such $t$ for a prefix by Mapika's divisor test ($W\mid 2AC\cdot(2BD)^2$).

## 1. Summary

* **Not closed.** I could not prove H4's first lemma ($\max(X,U)>b_1^2$ for $L\ge5$), nor its four-way weakening, and
  no open board step is closed. All statements below are labelled.
* **New, branch-free, PROVED (C4–C6):** the uncancelled factors are *forced* at every prime outside a small set.
  For $p\nmid\Delta:=\gcd(A,C)\gcd(F,G)\gcd(A,F)\gcd(C,G)$ (so for every $p\nmid 2P$),
  $v_p(UV)=e_p^+$, $v_p(XY)=e_p^-$ with $e_p=v_p\big((q+4)t^2/q\big)$. In general
  $XUYV=H(\rho)\,(R'T')^2$ with $\rho=UV/XY=(I/J)^2(q+4)t^2/q$, $H$ = numerator·denominator.
  Consequences for any late tail ($N\ge3$, bad case): the **height sieve** $H(\rho)<a^2(a+1)^2\le(b_1-1)^2b_1^2$,
  the **J-window** $tI/(a(a+1))<J<tI\,a(a+1)\sqrt{(q+4)/q}$, and the **all-branch ceiling**
  $t<\gcd(t,2)\,a(a+1)\,P/I$; also $q(q+4)$ is $2Pt$-smooth up to a cofactor $<a^2(a+1)^2$, and
  $W'=W/(RT)$ is an integer supported on primes of $2Pt$.
* **COMPUTED:** H4's conjecture and the height-sieve conjecture survive every exact test run here for $L\ge5$
  (Section 4; 21167 words at $L=5$, cap 40, all $t$). With the sharpened constant $(b_1-1)b_1$ (C3), the height
  sieve (which never looks at $R,T$) and H4's four-way form reject **every** rational terminal word at
  $L=3,\dots,9$ in the tested boxes, whereas H4's original strong form fails at $L=3,4$. The unique near miss is
  the isolated word $(7,9,9,10;132)$, $q=143$.
* **DEAD_END (C10):** the remaining difficulty is entirely at primes of $\Delta\subseteq$ primes of $2P$, where the
  content $J=\gcd(F,G)$ can be as large as $tI/5$ (e.g. $(7,9,9,10;132)$); the folded Pell identity
  $R^2XV-T^2YU=\pm2P/(IJ)$ and the "Farey squeeze" carry no obstruction beyond the classical minimal-square-multiplier
  criterion. A proof of H4 still needs a genuinely new input at the primes of $P$.

## 2. Proved statements

### C1 — PROVED. Folded identities, recursion, and the involution picture
For every nondecreasing word and every $t$ with $W\mid 2t^2AC$, $q:=2t^2AC/W$:

1. $FG=t^2AC+2W$, hence $q+4=2FG/W$ and $qFG=(q+4)t^2AC$.
2. $AG-CF=2(AD-BC)=\pm2P$ (since $\det M_w=-w$).
3. **Shift recursion.** With $(A_2,B_2,C_2,D_2,F_2,G_2)$ the same quantities for the word $(b_2,\dots,b_n)$ and
   the same $t$: $A=b_1C_2$, $B=b_1D_2$, $C=b_1C_2+A_2$, $D=b_1D_2+B_2$, hence $F=b_1G_2$, $G=b_1G_2+F_2$.
   For the empty word $(A,B,C,D)=(1,0,1,1)$, $(F,G)=(t,t+2)$.
4. $I\mid P/b_n$ and $J\mid\gcd(t,2)\,P$. More precisely $J=\gcd(b_1G_2,F_2)\mid b_1J_2$ and
   $I=\gcd(b_1C_2,A_2)\mid b_1I_2$.
5. If the word is the orbit word of $\sqrt k$ with least tail $q$ at index $L+1$ then
   $a/\sqrt k=\mathcal M(y)$, $\mathcal M=\left(\begin{smallmatrix}A&B\\C&D\end{smallmatrix}\right)$,
   $y=x_L=t+t/\alpha$, and $a^2/k=AF/(CG)$. Geometrically: $\sigma(Y)=t-Y$ swaps $y,y'$ and fixes $\infty,t/2$;
   $\mathcal M\sigma\mathcal M^{-1}$ swaps $\pm a/\sqrt k$ and fixes $u=A/C=\mathcal M(\infty)$,
   $v=F/G=\mathcal M(t/2)$, so $(u,v;r,-r)$ is harmonic and $r^2=uv$.

*Proof.* (1) expand $(tA+2B)(tC+2D)$. (2) $AG-CF=2(AD-BC)$ and
$\det\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)\prod\det M_{b_i}=\pm P$.
(3) $M_{b_1}\Pi_2=\left(\begin{smallmatrix}b_1(\alpha_2+\gamma_2)&b_1(\beta_2+\delta_2)\\ \alpha_2&\beta_2\end{smallmatrix}\right)$
for $\Pi_2=\left(\begin{smallmatrix}\alpha_2&\beta_2\\ \gamma_2&\delta_2\end{smallmatrix}\right)=M_{b_2}\cdots M_{b_n}$, and
$(A_2,B_2,C_2,D_2)=(\alpha_2,\beta_2,\alpha_2+\gamma_2,\beta_2+\delta_2)$; left-multiply by
$\left(\begin{smallmatrix}1&0\\1&1\end{smallmatrix}\right)$. (4) $\gcd(b_1G_2,b_1G_2+F_2)=\gcd(b_1G_2,F_2)$ divides
$\gcd(b_1G_2,b_1F_2)=b_1J_2$; iterate down to $\gcd(t,t+2)=\gcd(t,2)$. Same for $I$, ending at the one-letter word
$(b_n,b_n+1)$ with $\gcd=1$. (5) is Mapika's radicand test (notes/mapika_terminal_words.md) rewritten: his matrix for
$(b_0,b_1,\dots)$ is $M_a\Pi=\left(\begin{smallmatrix}aC&aD\\A&B\end{smallmatrix}\right)$, and his
$kC(Ct+2D)=A(At+2B)$ becomes $kAF=a^2CG$. Directly: $x_1=\Pi(y)$, $a/\sqrt k=x_1/(x_1+1)$, the Galois conjugation
of $\mathbb Q(\sqrt k)=\mathbb Q(\sqrt{q(q+4)})$ (upstream `terminal_field`) sends $a/\sqrt k\mapsto -a/\sqrt k$
and $y\mapsto y'=t-y$ (as $y+y'=t$, $yy'=-t^2/q$). The harmonic statement: an involution with fixed points $u,v$ swaps
$Z,Z^*$ iff the cross-ratio $(u,v;Z,Z^*)=-1$, i.e. $2(ZZ^*+uv)=(u+v)(Z+Z^*)$; with $Z^*=-Z$ this is $Z^2=uv$.
(Explicitly $\mathcal M\sigma\mathcal M^{-1}\sim\left(\begin{smallmatrix}AG+CF&-2AF\\2CG&-(AG+CF)\end{smallmatrix}\right)$, of determinant
$-(AG-CF)^2=-4P^2$.) $\square$

### C2 — PROVED. Factorisation lemma (H4's claims, checked)
Let $m=2P/(IJ)$. Then: $m\in\mathbb Z$; $\gcd(XU,YV)=1$ so $a^2/k=XU/(YV)$ in lowest terms (orbit case);
$U/Y=f/d$ and $V/X=g/b$ in lowest terms; $qJ^2UV=(q+4)t^2I^2XY$;
$R^2XV-T^2YU=\pm m$ with $\gcd(R,m)=\gcd(T,m)=1$; and **$RT\mid W$**, so $W':=W/(RT)\in\mathbb Z$ with
$$qW'=2t^2I^2XY,\qquad (q+4)W'=2J^2UV,\qquad 2W'=J^2UV-t^2I^2XY.$$

*Proof.* $AG-CF=IJ(bg-df)=IJ(R^2XV-T^2YU)$ gives $IJ\mid 2P$ and the folded determinant.
Coprimality: $\gcd(X,Y)\mid\gcd(b,d)=1$, $\gcd(U,V)\mid\gcd(f,g)=1$, $\gcd(X,V)=\gcd(b/R,g/R)=1$,
$\gcd(U,Y)=\gcd(f/T,d/T)=1$. If a prime $p\mid R$ and $p\mid m$ then $p\mid T^2YU$, but $p\nmid T,Y$ ($R\mid b$,
$T,Y\mid d$) and $p\nmid U$ ($U\mid f$, $R\mid g$); symmetrically for $T$. The tail equation: substitute $A=IRX$, $C=ITY$, $F=JTU$,
$G=JRV$ in $qFG=(q+4)t^2AC$ and divide by $RT$. For $RT\mid W$: $W=tAD+tBC+2BD\equiv B(tC+2D)=BG\equiv0\pmod R$ because $R\mid A$ and
$R\mid G$; likewise $W\equiv D(tA+2B)=DF\equiv0\pmod T$; and $\gcd(R,T)\mid\gcd(b,d)=1$. The three displayed
identities are $q=2t^2AC/W$, $q+4=2FG/W$ (C1(1)) and their difference. $\square$

### C3 — PROVED. Reduction, with the sharpened constant $b_1-1$
In a late tail ($N\ge3$): $XU\mid a^2$, $YV\mid k$, $a\le b_1-1$, $k\le(a+1)^2-2$. Conversely a rational terminal
word gives a late tail iff the least $a_0$ with $XU\mid a_0^2$ satisfies $a_0^2YV<(a_0+1)^2XU$.
Hence H4's four-way statement may be weakened to: **$\max(X,U)>(b_1-1)^2$ or $\max(Y,V)\ge b_1^2$**, and the even
weaker $XU>(b_1-1)^2$ or $YV\ge b_1^2$ already suffices.

*Proof.* $kXU=a^2YV$ with $\gcd(XU,YV)=1$. A late tail is in the bad case, so $g:=k-a^2\le 2a-1$
(upstream `explicit_two` handles $g\mid 2a^2$, in particular $g=2a$). Then $x_1=a(a+\sqrt k)/g>a+1$:
at $g=2a-1$, $\sqrt{a^2+2a-1}>a+1-1/a$ gives $a(a+\sqrt k)>2a^2+a-1=(a+1)g$, and lowering $g$ by one lowers
$(a+1)g$ by $a+1$ but $a\sqrt{a^2+g}$ by less than $1/2$. (This is the step already used in r06 test1 C5.) So
$b_1\ge a+1$. Converse: $r^2=(A/C)(F/G)<1$ because $A<C$, $B<D$. Put
$k=a_0^2YV/(XU)\in\mathbb Z$; then $1<k/a_0^2<(1+1/a_0)^2$ gives $a_0=\lfloor\sqrt k\rfloor$,
$x_1=r/(1-r)>a_0$ with $r=\mathcal M(y)$, and Mapika's lemma gives the digits; $k$ is not a square as $r$ is
irrational. $\square$

### C4 — PROVED. Support lemma (branch-free; the new structural input)
Put $\Delta=\gcd(A,C)\gcd(F,G)\gcd(A,F)\gcd(C,G)$; every prime of $\Delta$ divides $2P$ (as $\gcd(A,F)=\gcd(A,2B)$,
$\gcd(C,G)=\gcd(C,2D)$ and $\gcd(A,B),\gcd(C,D)\mid P$). Let $e_p=v_p(FG/AC)=v_p\big((q+4)t^2/q\big)$.

**(i)** If $p\nmid\Delta$ then either $p\nmid UY$, $v_p(X)=e_p^-$, $v_p(V)=e_p^+$, or $p\nmid XV$,
$v_p(Y)=e_p^-$, $v_p(U)=e_p^+$. In particular $v_p(UV)=e_p^+$, $v_p(XY)=e_p^-$. This holds for every $p\nmid 2P$.

**(ii)** For every prime, $v_p(XUYV)\ge|v_p(\rho)|$ where
$$\rho:=\frac{UV}{XY}=\frac{fg}{bd}=\Big(\frac IJ\Big)^2\frac{(q+4)t^2}{q},\qquad XUYV=H(\rho)\,(R'T')^2,$$
$H(\rho)$ = numerator·denominator of $\rho$ in lowest terms, $R'=\gcd(b,f)$, $T'=\gcd(d,g)$.

*Proof.* (i) $p\nmid\Delta$ means $p$ divides at most one of each pair $\{A,C\},\{F,G\},\{A,F\},\{C,G\}$, so the set
of entries among $A,C,F,G$ divisible by $p$ is contained in $\{A,G\}$ or in $\{C,F\}$. Also $p\nmid IJ$, so
$v_p(b)=v_p(A)$ etc. In the first case $v_p(R)=\min(v_p A,v_p G)$, $v_p(X)=v_pA-v_pR$, $v_p(V)=v_pG-v_pR$, one of
which is $0$, and $v_pV-v_pX=v_pG-v_pA=v_p(FG/AC)=e_p$; $p\nmid C,F$ so $p\nmid Y,U$. The second case is symmetric.
(ii) $\rho=UV/XY$ follows from $U/Y=f/d$, $V/X=g/b$ (C2), and $fg/(bd)=(I/J)^2FG/(AC)$ with C1(1). As
$\gcd(f,g)=\gcd(b,d)=1$, $\gcd(fg,bd)=\gcd(f,b)\gcd(f,d)\gcd(g,b)\gcd(g,d)=R'TRT'$, so
$H(\rho)=bdfg/(RTR'T')^2=XUYV/(R'T')^2$. $\square$

### C5 — PROVED. Height sieve, J-window and an all-branch ceiling for $t$
In a late tail (any $L$), with $a\le b_1-1$ (C3):

1. **Height sieve:** $H(\rho)\le XUYV\le a^2k<a^2(a+1)^2\le(b_1-1)^2b_1^2$.
2. **J-window:** $\dfrac{tI}{a(a+1)}<J<tI\,a(a+1)\sqrt{\dfrac{q+4}{q}}$.
3. **Ceiling:** $t<\dfrac{J\,a(a+1)}{I}\le\gcd(t,2)\,\dfrac{a(a+1)P}{I}\le\dfrac{2(b_1-1)b_1P}{I}$, on **every** branch.
4. **Smoothness:** with $(q+4)t^2/q=N/D$ in lowest terms, $s_\Delta(N)\,s_\Delta(D)<a^2(a+1)^2$, where $s_\Delta$ is the
   largest divisor prime to $\Delta$. In particular the part of $q(q+4)$ prime to $2Pt$ is $<a^2(a+1)^2$, and the
   part $t_0$ of $t$ prime to $2Pq(q+4)$ satisfies $t_0<a(a+1)$.

*Proof.* (1) C4(ii) and C3. (2) $\rho=n/d\le n\le H(\rho)$ and $1/\rho\le d\le H(\rho)$, with
$\rho>(tI/J)^2$ since $(q+4)/q>1$. (3) is (2) with C1(4). (4) By C4(i), for $p\nmid\Delta$ the $p$-part of $N$
(resp. $D$) equals that of $UV$ (resp. $XY$). For $p\nmid 2Pt$, $e_p=v_p(q+4)-v_p(q)$ and $p$ divides at most one of
$q,q+4$, so $|e_p|=v_p(q(q+4))$. For $p\mid t_0$, $e_p=2v_p(t)$. $\square$

*Remark.* (3) is a polynomial bound in the digits valid off the distinguished branch too; Mapika's divisor bound
only gives $t\le 2AC(2BD)^2/E\approx P^5$. Script `fold.py:tails_window` enumerates exactly the window of (3).

### C6 — PROVED. The cross-cancellation is the prime-to-$2Pt$ part of $W$
For $p\nmid 2Pt$: $v_p(W)=v_p(RT)$. Hence $W'=W/(RT)$ (C2) has all prime factors in $2Pt$, the prime-to-$2Pt$ part
of $q$ divides $XY$ and that of $q+4$ divides $UV$.

*Proof.* Use $q=2t^2AC/W$, $q+4=2FG/W$ and the support cases of C4(i) ($p\nmid 2P\Rightarrow p\nmid\Delta$).
Support in $\{A,G\}$: $v_pW=v_pA-v_pq=v_pG-v_p(q+4)$; if $p\nmid q+4$ then $v_pW=v_pG\le v_pA$ so
$v_pW=\min=v_pR$; if $p\nmid q$ then $v_pW=v_pA\le v_pG$, again $=v_pR$; $p\nmid T$. Support in $\{C,F\}$ is
symmetric. Empty support: $v_pW=-v_pq\ge0$ forces $v_pW=0=v_p(RT)$. $\square$

### C7 — PROVED. A first-digit obstruction
In a late tail with $n\ge2$, $b_1$ has a prime factor dividing $CG$, equivalently dividing $b_2C_3G_3$
(level-3 quantities of C1(3)). More precisely the part of $b_1$ prime to $CG$ divides $a$.

*Proof.* $b_1\mid A$ and $b_1\mid F$ (C1(3)). If $p\mid b_1$, $p\nmid CG$ then
$v_p(XU)-v_p(YV)=v_p(AF)-v_p(CG)\ge 2v_p(b_1)$, and $XU\mid a^2$ gives $v_p(a)\ge v_p(b_1)$. If every prime of
$b_1$ were of this kind, $b_1\mid a$, contradicting $1\le a\le b_1-1$. Finally $p\mid b_1$ gives
$C\equiv A_2=b_2C_3$ and $G\equiv F_2=b_2G_3\pmod p$. $\square$

*Addendum to C2/C4 (PROVED, immediate).* If a prime $p\mid 2P$ divides $RT$ then $v_p(IJ)=v_p(2P)$ (because
$\gcd(RT,2P/(IJ))=1$). Hence for $p\mid 2P$ with $v_p(IJ)<v_p(2P)$ there is no crossed cancellation at $p$:
$v_p(X)=v_p(A/I)$, $v_p(U)=v_p(F/J)$, $v_p(Y)=v_p(C/I)$, $v_p(V)=v_p(G/J)$. In words: the
"free" factors $R,T$ live only on primes outside $2P$ (where C4/C6 pin them to $W$) and on primes where the two contents
$I,J$ together absorb the *whole* $p$-part of $2P$.

## 3. What fails (DEAD_END), precisely

**C10 — DEAD_END.** The following routes inside H4 were checked and carry no obstruction beyond the classical
"minimal square multiplier" criterion ($a_0(XU)<x_1$, C3):

1. *Folded Pell identity.* $R^2XV-T^2YU=\pm m$ is the norm equation of $\xi=cRXV+aT\sqrt k\in\mathbb Z[\sqrt k]$
   (with $a^2=cXU$, $k=cYV$): $N(\xi)=\pm c^2mXV$; likewise $cTYU+aR\sqrt k$ has norm $\mp c^2mYU$. For fixed small
   $(X,Y,U,V,m)$ its solutions $(R,T)$ form orbits under the unit group of $\mathbb Z[\sqrt k]$, which is not
   controlled by the digits. So the identity cannot bound $R,T$ (this is the r06/test3 "unit ceiling" wall again).
2. *Farey squeeze.* $u_0=aC/A=aTY/(RX)$ and $v_0=aG/F=aRV/(TU)$ satisfy $u_0v_0=k$, $|u_0-v_0|=2aP/(AF)=am/(RTXU)$.
   The Farey bound $|u_0-v_0|\ge 1/(\mathrm{den}\,u_0\,\mathrm{den}\,v_0)$ yields only
   $am\ge\gcd(RX,a)\gcd(TU,a)$, which is implied by $m\ge1$ and $\gcd(X,a)\gcd(U,a)\ge\sqrt{XU}$, $a\ge\sqrt{XU}$:
   vacuous.
3. *Local valuations at $p\mid\Delta$.* Away from $\Delta$ everything is determined by $(q,t)$ (C4). At
   $p\mid\Delta$ the only parity constraint is $v_p(\rho)\equiv v_p(u)\pmod 2$ ($q(q+4)=c^2u$), giving
   $H(\rho)\ge u$, which is the known terminal-field fact and compatible with $u<(a+1)^2$.
4. *The J-window is attained.* $J$ can be as large as the window demands: $(7,9,9,10;132)$, $q=143$, has $I=9$,
   $J=252$, $tI/J=4.71<b_1(b_1-1)=42$, $X=5$, $U=55$, $Y=13$, $V=27$, $\rho=297/13$, $H(\rho)=3861$. In the full
   $L=5$, cap $24$ box, 2274 of 4452 rational terminal words lie in the (looser, $b_1(b_1+1)$) window. So C5(2)–(3)
   are genuine restrictions but not contradictions.
5. *H4's strong form is not the right invariant at $L\le4$*: $(8,8,15;50)$, $q=52$ has $X=13,U=14\le 64$; at
   $L=3$ there are 6 violations up to cap 120. The family $(m,m,m;\,2m(m+1)(m+2))$, $q=2m(m+2)^2$ has
   $U=(m+1)^2$ exactly (COMPUTED for $2\le m\le15$), so at $L=4$ the constant $b_1^2$ cannot be raised to
   $(b_1+1)^2$. None of these is a real orbit ($a_0(XU)>b_1$). The $L\ge5$ cutoff in H4 is an artefact of the constant
      $b_1^2$: with the sharpened constants of C3 (H4w) or with the height sieve (C9) no cutoff is needed in the data.

**Diagnosis.** After C4–C6 the whole problem sits at primes $p\mid\Delta$ (a subset of the primes of $2P$, always
containing those of $b_1$), where the size of the folded content $J=\gcd(F,G)\mid\gcd(t,2)P$ is the decisive
quantity. A proof of H4 (or of the height-sieve conjecture C9) needs an *upper* bound
$J\le tI/((b_1-1)b_1)$ or an arithmetic reason why $J$ in the window forces $H(\rho)$ large. I found neither.

## 4. Computations (exact integer/Fraction arithmetic; all $t$ by Mapika's divisor test unless stated)

### C8 — COMPUTED.
* `verify.py`: every algebraic claim of C1(1)–(4), C2 (incl. $RT\mid W$, the $W'$ identities), C4 (both parts,
  with $\Delta$) and C6 ($W'$ is $2Pt$-smooth) asserted on all rational terminal words of the boxes
  $(L,\text{cap})=(4,16),(5,14),(6,9),(7,7)$: 395, 1067, 758, 623 words, all passed. `search.py` additionally
  asserted the 2P-version of C4 on $(5,32),(6,16),(7,11),(8,9)$ (11820, 5333, 3443, 3185 words incl. $b_1=1$).
* `search2.py` (all $t$, $2\le b_1\le\dots\le b_n\le$ cap), counting violations of
  H4s: $\max(X,U)\le b_1^2$; H4w: $\max(X,U)\le(b_1-1)^2$ and $\max(Y,V)<b_1^2$;
  HS: $H(\rho)<(b_1-1)^2b_1^2$; REAL: integer radicand (C3 criterion):

| $L$ | cap | words | H4s | H4w | HS | REAL | closest H4s ratio $\max(X,U)/b_1^2$ |
|---|---:|---:|---:|---:|---:|---:|---|
| 2 | 400 | 0 | 0 | 0 | 0 | 0 | — (no rational terminal words found) |
| 3 | 120 | 7140 | **6** | 0 | 0 | 0 | 0.6427 at $(36,44;3256)$, $q=3328$ |
| 4 | 40 | 2762 | **1** | 0 | 0 | 0 | 0.2188 at $(8,8,15;50)$, $q=52$ |
| 5 | 40 | 21167 | 0 | 0 | 0 | 0 | 1.1224 at $(7,9,9,10;132)$, $q=143$ |
| 6 | 20 | 8899 | 0 | 0 | 0 | 0 | 7.694 at $(6,6,6,6,10;252)$, $q=273$ |
| 7 | 13 | 4460 | 0 | 0 | 0 | 0 | 19.0 at $(3,3,4,4,4,5;30)$, $q=34$ |
| 8 | 11 | 4414 | 0 | 0 | 0 | 0 | 29.75 at $(2,2,3,8,8,9,9;970)$, $q=1067$ |
| 9 | 9 | 3114 | 0 | 0 | 0 | 0 | 256.25 at $(2,2,2,2,3,3,7,7;70)$, $q=78$ |

  Closest HS ratios $H(\rho)/((b_1-1)b_1)^2$: 8.17 ($L=3$, $(6,6;84)$), 1.451 ($L=4$, $(8,8,15;50)$),
  2.189 ($L=5$, $(7,9,9,10;132)$), 167.4 ($L=6$), 87.0 ($L=7$), 37231 ($L=8$), $4.9\cdot10^5$ ($L=9$).
  **With the sharpened constant $(b_1-1)b_1$ of C3, both H4w and HS hold already at $L=3,4$ in these boxes**, while
  H4's original strong form fails there.
* `nearconst.py` (H4's suggested near-equality direction; $b_1=m$, other prefix digits in $[m,m+D]$, all $t$):
  $L=5$, $m\le60$, $D=4$: 1311 words, closest ratio 1.1224 (the same word), next 45.1; $L=6$, $m\le30$, $D=3$:
  765 words, closest 18.6. So the near-equality point $(7,9,9,10;132)$ is **isolated**, not the start of a family
  in these boxes.
* `sieve_stats.py` (constants $(b_1-1)b_1$): on $L=5$, cap 20 (2534 words) the smoothness test C5(4) alone, with
  $s_{2P}$ in place of $s_\Delta$, rejects 2533; the height sieve rejects all 2534; the ceiling C5(3) rejects 1589; C7
  rejects 247. On $L=6$, cap 12 (1394 words): smoothness 1394, height 1394, ceiling 1338, C7 57.

## 5. Conjectures

### C9 — CONJECTURED. Height-sieve conjecture (R,T-free, branch-free)
For every rational terminal word with $n=L-1\ge2$ and $b_1\ge2$,
$$H\!\left(\Big(\frac{\gcd(A,C)}{\gcd(F,G)}\Big)^2\frac{(q+4)t^2}{q}\right)\ \ge\ (b_1-1)^2b_1^2 .$$
By C5(1) this implies that there is no late tail at all ($N\ge3$), i.e. the full target (for $n\ge4$ alone it
already suffices together with NB21). It involves only the two
contents $I,J$ and $(q,t)$, not the crossed gcds; by C5(2) it is automatic unless $J$ lies in the window
$\big(tI/((b_1-1)b_1),\ tI(b_1-1)b_1\sqrt{(q+4)/q}\big)$. Evidence: Section 4 (0 violations at $L=3,\dots,9$;
worst ratio 1.45 at $L=4$, 2.19 at $L=5$). Unlike H4's strong form it needs **no length cutoff** in the tested
boxes; at $L\le4$ it is consistent with (and would reprove) upstream `four_to_two` and NB21.

### C9' — CONJECTURED (H4 as stated, unchanged). $\max(X,U)>b_1^2$ for $L\ge5$. Evidence: Section 4.

### Suggested next step (not done)
Prove an upper bound for the folded content $J=\gcd(F,G)$ in the window regime. Since
$J=\gcd(b_1G_2,F_2)$ and recursively $J\mid b_1J_2\mid\dots$, and since (Addendum) crossed cancellation at a prime of
$2P$ forces $v_p(IJ)=v_p(2P)$, the natural target is: *for $n\ge4$, $IJ\le 2P/\mu$ with $\mu$ large enough to push
$J$ below the window, unless $H(\rho)$ is already large.* The single near case $(7,9,9,10;132)$ has $m=2P/(IJ)=5$,
i.e. the contents absorb all of $2P$ except the prime $5$ of $b_4$.

## 6. Files
`fold.py` (core: matrices, all-$t$ enumeration, window enumeration, radicand test), `verify.py` (C1/C2/C4/C6
assertions), `search.py`, `search2.py` (H4s/H4w/HS/REAL counts), `height_sieve.py`, `support_stats.py`,
`sieve_stats.py`, `nearconst.py`, `wsearch.py` (window-only search); outputs `out_L*.txt`, `s2_L*.txt`, `nc_L*.txt`.
Reproduce e.g. `python search2.py 5 40`, `python verify.py 5 14`.

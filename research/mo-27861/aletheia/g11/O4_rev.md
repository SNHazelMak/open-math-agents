# O4 — 2-cycles whose centre is cyclic of prime-power order, of order $p^2$, or of order $pq$

Revision of `O4_gen.md` after `O4_ver1.md` (round g11). Extends `g10/O3_rev.md` (prime centres)
using a **prime-transfer / splitting lemma** for prime-order elements of $Z(\operatorname{Aut}G)$
whose order does not divide $|Z(G)|$.

Notation. $Z(G)$ is the centre, $\pi(m)$ the set of primes dividing $m$, $\pi(G)=\pi(|G|)$.
For a set $\Pi$ of primes, $m_\Pi$ is the largest divisor of $m$ supported on $\Pi$,
and $m_{\Pi'}=m/m_\Pi$; we write $p$ for $\{p\}$ in these subscripts. Fixed-point-free
means fixing no element except the identity.
A *2-cycle* is a pair of finite groups $K,L$ with $\operatorname{Aut}K\cong L$ and
$\operatorname{Aut}L\cong K$. A *cycle* is a sequence $G_0,\dots,G_n=G_0$ with
$\operatorname{Aut}G_i\cong G_{i+1}$. Always $|\operatorname{Aut}G|=|G|\,|\operatorname{Out}G|/|Z(G)|$ (F1 of O3).

## Claim

**Lemma S (splitting).** Let $G$ be a finite group and $\alpha\in Z(\operatorname{Aut}G)$ of prime
order $r$ with $r\nmid|Z(G)|$. Put $Z=Z(G)$, $C=C_Z(\alpha)$, $E=[Z,\alpha]$ and
$N=\{g\in G: g^{-1}\alpha(g)\in C\}$. Then $E\neq1$, $G=N\times E$, $Z(N)=C$,
$\gcd(|E|,|Z(N)|)=1$, $\operatorname{Hom}(N,E)=1$, restriction gives
$\operatorname{Aut}G=\operatorname{Aut}N\times\operatorname{Aut}E$, $\alpha|_E$ is fixed-point-free,
and $r\mid s-1$ for **every** prime $s\mid|E|$. In particular
$$\pi\big(Z(\operatorname{Aut}G)\big)\ \subseteq\ \pi(Z(G))\ \cup\bigcup_{s\in\pi(Z(G))}\pi(s-1).\tag{S'}$$

**Lemma Z.** If $A$ is a finite abelian $s$-group and $\zeta\in Z(\operatorname{Aut}A)$ has prime order
$r\neq s$, then $\zeta$ is fixed-point-free and $r\mid s-1$.

**Corollary T (prime transfer on cycles).** In any cycle $G_0\to\dots\to G_n=G_0$, either all
centres are trivial, or the largest prime dividing $\prod_i|Z(G_i)|$ divides every $|Z(G_i)|$.

**Theorem A.** Let $K,L$ be a 2-cycle.

1. *(general $p$-group centre)* If $Z(K)\ne1$ is a $p$-group, then $p\mid|Z(L)|$,
   $\pi(Z(L))\subseteq\{\ell\le p\}$, and if $Z(L)$ is not a $p$-group then $p$ is odd,
   $K=N\times Z(K)$ with $Z(N)=1$, $\operatorname{Hom}(N,Z(K))=1$ and
   $L\cong\operatorname{Aut}N\times\operatorname{Aut}Z(K)$, $Z(L)\cong Z(\operatorname{Aut}Z(K))$.
2. *(cyclic $p$-power or order $p^2$)* If $Z(K)\cong C_{p^a}$ ($a\ge1$) or $|Z(K)|=p^2$, then
   $Z(L)$ is a nontrivial $p$-group; $\operatorname{Out}K$, $\operatorname{Out}L$ are $p$-groups with
   $|\operatorname{Out}K|\,|\operatorname{Out}L|=|Z(K)|\,|Z(L)|$; $|K|_{p'}=|L|_{p'}$; and if $K$ or $L$
   is nilpotent then both are $p$-groups.
3. *($|Z(K)|=pq$, $p<q$ primes)* Then $Z(L)$ is a $\{p,q\}$-group of order divisible by $q$;
   $\operatorname{Out}K$, $\operatorname{Out}L$ are $\{p,q\}$-groups with
   $|\operatorname{Out}K|\,|\operatorname{Out}L|=pq\,|Z(L)|$, and $|K|_{\{p,q\}'}=|L|_{\{p,q\}'}$.

**Computational corollary C.** Let $\{K,L\}$ be a 2-cycle with $K\not\cong L$ and with $Z(K)$ cyclic of prime-power
order, of order $p^2$, or of order $pq$ (i.e. a 2-cycle covered by Theorem A(2) or A(3)). Then
**no member of $\{K,L\}$ has order $n\le511$ with $n\notin\{256,384\}$.** Thus either both
members have order $>511$, or one has order $256$ or $384$ and the other has order $>511$
(by the verified census). For the two exceptional orders the filters leave 53,015 and 16,778
candidates respectively, not processed by the automorphism-group stages. Proof: §5 reduces
the non-exceptional case with partner of order $>511$ to the finite necessary conditions
(P), (H), the role conditions, (G), (F), (I), (A), and the GAP/Python checks below verify that
no group in that range satisfies all of them.

## Proof

### 0. Standard facts

* (F1) $|\operatorname{Aut}G|=|G||\operatorname{Out}G|/|Z(G)|$; hence for a 2-cycle
  $|\operatorname{Out}K|=|L||Z(K)|/|K|$, $|\operatorname{Out}L|=|K||Z(L)|/|L|$ and
  $|\operatorname{Out}K||\operatorname{Out}L|=|Z(K)||Z(L)|$.
* (F2) Write $\iota_x(g)=xgx^{-1}$. Since $\beta\iota_x\beta^{-1}=\iota_{\beta(x)}$,
  an automorphism $\beta$ centralises $\operatorname{Inn}G$ iff $x^{-1}\beta(x)\in Z(G)$
  for all $x$. These are the central automorphisms $\operatorname{Aut}_c(G)$, including
  $Z(\operatorname{Aut}G)$. The assignment $\beta\mapsto(x\mapsto x^{-1}\beta(x))$
  gives an injection of sets $\operatorname{Aut}_c(G)\to\operatorname{Hom}(G,Z(G))$
  (multiplicativity of the inner map is checked in §1, and the values determine $\beta$),
  so $|Z(\operatorname{Aut}G)|\le|\operatorname{Hom}(G^{ab},Z(G))|$.
* (F3) If $Z(N)=1$ then $Z(\operatorname{Aut}N)=1$: by (F2) a central $\beta$ satisfies
  $n^{-1}\beta(n)\in Z(N)=1$.
* (F4) Coprime action: if a group $\langle\alpha\rangle$ of order $m$ coprime to $|A|$ acts on
  a finite abelian group $A$, then $A=C_A(\alpha)\times[A,\alpha]$. Indeed the homomorphism
  $a\mapsto a^{-1}\alpha(a)$ has kernel $C_A(\alpha)$ and image $[A,\alpha]$, both
  $\alpha$-invariant. If $b=a^{-1}\alpha(a)$ is fixed by $\alpha$, then
  $b^m=\prod_{j=0}^{m-1}\alpha^j(b)=a^{-1}\alpha^m(a)=1$, hence $b=1$. Thus the factors
  intersect trivially and their orders multiply to $|A|$.
* (F5) For finite abelian $A,B$: $\operatorname{Hom}(A,B)\ne1$ iff $\gcd(|A|,|B|)\ne1$.
  Indeed, for cyclic summand orders $a_i$ of $A$ and $b_j$ of $B$, the Hom order is
  $\prod_{i,j}\gcd(a_i,b_j)$: the image in $C_{b_j}$ of a generator of $C_{a_i}$
  can be any element killed by $a_i$, independently for each pair.
* (F6) For a finite abelian group $A$, inversion
  $a\mapsto a^{-1}$ commutes with every automorphism, so it lies in $Z(\operatorname{Aut}A)$; it is
  nontrivial when $|A|$ is odd and $>1$.
* (O1) (g10/O1_rev.md, verified) On a cycle, $G_i/F(G_i)$ is invariant, so if one member is
  nilpotent all are. Also $|O_\ell(G_{i+1})|\,|Z(G_i)|_\ell=|O_\ell(G_i)|\,|\operatorname{Out}G_i|_\ell$
  for every prime $\ell$.
* (Gaschütz 1966, *J. Algebra* 4, "Nichtabelsche $p$-Gruppen besitzen äussere $p$-Automorphismen")
  A finite nonabelian $p$-group $P$ has $p\mid|\operatorname{Out}P|$, hence
  $|\operatorname{Aut}P|\ge p\,|P|/|Z(P)|$.

### 1. Proof of Lemma S

Let $f(g)=g^{-1}\alpha(g)$. By (F2), $f(g)\in Z$. It is a homomorphism:
$f(gh)=h^{-1}g^{-1}\alpha(g)\alpha(h)=h^{-1}f(g)\alpha(h)=f(g)f(h)$, since $f(g)$ is central.

*(i) $\alpha|_Z\ne1$.* Otherwise $\alpha$ fixes every $f(g)\in Z$. By induction
$\alpha^k(g)=gf(g)^k$, because $\alpha^{k+1}(g)=\alpha(g)\alpha(f(g))^k=gf(g)f(g)^k$.
Then $\alpha^r=1$ gives $f(g)^r=1$. As $r\nmid|Z|$ this forces $f(g)=1$ for all $g$, so
$\alpha=1$, a contradiction.

*(ii) Splitting.* By (F4), $Z=C\times E$, where $E=[Z,\alpha]$ is nontrivial by (i) and
$C_E(\alpha)=1$. Let $\rho:Z\to E$ be the projection with kernel $C$. It commutes with $\alpha$
because both factors are $\alpha$-invariant. Put $F=\rho\circ f:G\to E$.

For $e\in E$ we have $f(e)=e^{-1}\alpha(e)\in E$, so $F(e)=e^{-1}\alpha(e)$. This is an injective
endomorphism of $E$ (its kernel is $C_E(\alpha)=1$), hence bijective. So $F$ is onto,
$N=\ker F=\{g:f(g)\in C\}$ is normal of index $|E|$, and $N\cap E=1$. Since $E$ is central,
$G=N\times E$.

$F(\alpha(g))=\rho(\alpha(f(g)))=\alpha(F(g))$, so $\alpha(N)=N$; also $\alpha(E)=E$.
$C\le N$ because $f(c)=1$ for $c\in C$. Now $Z(G)=Z(N)\times E$ and $Z(N)=Z\cap N$. Comparing
orders with $Z=C\times E$ gives $Z(N)=C$. Write $\alpha_N=\alpha|_N$ and $\alpha_E=\alpha|_E$; then
$\alpha_N$ fixes $Z(N)=C$ pointwise and $\alpha_E$ is fixed-point-free.

*(iii) $\gcd(|E|,|Z(N)|)=1$.* For $h\in\operatorname{Hom}(E,Z(N))$, the map
$\sigma_h(ne)=n\,h(e)\,e$ is an endomorphism ($h(e),e$ central). It is injective, since the
$E$-component of $n h(e) e$ is $e$. So $\sigma_h$ is an automorphism, and it commutes with
$\alpha$. Using $\alpha(h(e))=h(e)$ we get $\alpha\sigma_h(ne)=\alpha(n)h(e)\alpha(e)$ and
$\sigma_h\alpha(ne)=\alpha(n)h(\alpha(e))\alpha(e)$. Hence $h(e^{-1}\alpha(e))=1$ for all $e$.
Since $e\mapsto e^{-1}\alpha(e)$ is onto $E$, $h=1$. By (F5), $\gcd(|E|,|Z(N)|)=1$.

*(iv) $\operatorname{Hom}(N,E)=1$.* For $g\in\operatorname{Hom}(N,E)$, $\tau_g(ne)=n\,g(n)\,e$ is an
automorphism: a homomorphism because $g(n)$ is central, injective by looking at the
$N$-component. It commutes with $\alpha$, so $\alpha_E\circ g=g\circ\alpha_N$. Now
$\alpha_N(n)=nf(n)$ with $f(n)\in Z\cap N=Z(N)$, and $g$ kills $Z(N)$ by coprimality (iii).
So $g\circ\alpha_N=g$, i.e. $g(N)\le C_E(\alpha)=1$.

*(v) $\operatorname{Aut}G=\operatorname{Aut}N\times\operatorname{Aut}E$.* By (iii), $E$ is the Hall
$\pi(E)$-subgroup of the abelian group $Z(G)=Z(N)\times E$, so it is characteristic. For
$\beta\in\operatorname{Aut}G$, the composite $N\xrightarrow{\beta}G\to G/N\cong E$ lies in
$\operatorname{Hom}(N,E)=1$, so $\beta(N)\le N$, with equality by finiteness. Restriction to
the two factors therefore defines a homomorphism
$\operatorname{Aut}G\to\operatorname{Aut}N\times\operatorname{Aut}E$, injective since $G=NE$.
For any $\varphi\in\operatorname{Aut}N$ and $\psi\in\operatorname{Aut}E$, define
$\widetilde\beta(ne)=\varphi(n)\psi(e)$. This is well-defined by uniqueness of the direct
product coordinates, multiplicative since $E\le Z(G)$, and invertible by the same construction
with $\varphi^{-1},\psi^{-1}$. Its restrictions are $\varphi,\psi$. Thus componentwise extension
is inverse to restriction, proving the isomorphism. Consequently
$Z(\operatorname{Aut}G)=Z(\operatorname{Aut}N)\times Z(\operatorname{Aut}E)$ and
$\alpha_E\in Z(\operatorname{Aut}E)$.

*(vi) $r\mid s-1$.* $E=\prod_sE_s$ (Sylow subgroups) and $\operatorname{Aut}E=\prod_s\operatorname{Aut}E_s$.
For each $s\in\pi(E)$, $\alpha_E|_{E_s}$ is central in $\operatorname{Aut}E_s$, nontrivial (it is
fixed-point-free on $E_s\neq1$) and of order $r$. Also $r\neq s$ because $r\nmid|Z|$. Lemma Z
gives $r\mid s-1$.

(S') follows: a prime $r\in\pi(Z(\operatorname{Aut}G))\setminus\pi(Z(G))$ is the order of some
$\alpha\in Z(\operatorname{Aut}G)$, and $\pi(E)\subseteq\pi(Z(G))$. $\square$

### 2. Proof of Lemma Z

Write $A=C\times D$ with $C=C_A(\zeta)$ and $D=[A,\zeta]$ (F4). $D\ne1$ since $\zeta\ne1$.

Suppose $C\ne1$. Choose a nonzero $h\in\operatorname{Hom}(D,C)$, which exists by (F5) since both are
$s$-groups. Then $\theta(cd)=c\,h(d)\,d$ is an automorphism, as in §1(iii).
$\zeta\theta=\theta\zeta$ gives $h(\zeta(d))=h(d)$. But $d\mapsto d^{-1}\zeta(d)$
is a bijection of $D$ since its kernel is $C\cap D=1$, so $h$ kills all of $D$,
a contradiction. So $C=1$ and $\zeta$
is fixed-point-free.

By the structure theorem write $A=\langle x\rangle\times B$ with $|x|=\exp A=s^e$ and
$B=\prod_{j=1}^t\langle b_j\rangle$, where $|b_j|=s^{d_j}$ and $1\le d_j\le e$.
For $g\in\operatorname{Hom}(B,\langle x\rangle)$, the map $t_g(x^ib)=x^i g(b)\,b$ is an
automorphism with inverse $t_{g^{-1}}$ (pointwise inverse). It fixes every element of
$\langle x\rangle$ and fixes $x^ib$ exactly when $g(b)=1$. If $b=\prod_j b_j^{u_j}\ne1$,
choose $j$ with $s^{d_j}\nmid u_j$. Project onto this summand and embed it into
$\langle x\rangle$ by $b_j\mapsto x^{s^{e-d_j}}$. The composite $g$ satisfies
$g(b)=x^{u_j s^{e-d_j}}\ne1$. Thus the common fixed set is exactly $\langle x\rangle$,
also when $B=1$. For any common fixed point $a$, $t_g(\zeta(a))=\zeta(t_g(a))=\zeta(a)$
for every $g$. Hence $\zeta$ preserves $\langle x\rangle$ and $\zeta(x)=x^k$.

Let $y=x^{s^{e-1}}$, of order $s$. Then $\zeta(y)=y^k$ with $k\not\equiv1\pmod s$ (fixed-point-free)
and $k^r\equiv1\pmod s$. So the order of $k$ in $(\mathbb Z/s)^\times$ is $r$, and $r\mid s-1$. $\square$

### 3. Proof of Corollary T

If every centre is trivial there is nothing to prove. Otherwise let $q$ be the largest prime
dividing $\prod|Z(G_i)|$. Suppose $q$ does not divide every
$|Z(G_i)|$. Going round the cycle, there is an $i$ with $q\nmid|Z(G_i)|$ and
$q\mid|Z(G_{i+1})|=|Z(\operatorname{Aut}G_i)|$. Lemma S, applied to $G_i$ and an element of order
$q$ in $Z(\operatorname{Aut}G_i)$, gives a prime $s\in\pi(Z(G_i))$ with $q\mid s-1$, so $s>q$.
This contradicts maximality. $\square$

### 4. Proof of Theorem A

Throughout, $L=\operatorname{Aut}K$ and $K=\operatorname{Aut}L$ up to isomorphism, so
$Z(L)\cong Z(\operatorname{Aut}K)$ and $Z(K)\cong Z(\operatorname{Aut}L)$.

**(1)** Let $Z(K)$ be a nontrivial $p$-group. By Corollary T, the largest prime of
$|Z(K)||Z(L)|$ divides $|Z(K)|$, so it is $p$; hence $p\mid|Z(L)|$ and
$\pi(Z(L))\subseteq\{\ell\le p\}$. Let $r\in\pi(Z(L))$ with $r\ne p$. Then $r<p$, so $p$ is odd.
Apply Lemma S to $K$ and $\alpha\in Z(\operatorname{Aut}K)$ of order $r$ (note $r\nmid|Z(K)|$).
This gives $K=N\times E$ with $E\ne1$ and $Z(N)$ both $p$-groups of coprime orders, so
$Z(N)=1$ and $E=Z(K)$. Also $\operatorname{Hom}(N,Z(K))=1$,
$L\cong\operatorname{Aut}N\times\operatorname{Aut}Z(K)$, and by (F3)
$Z(L)\cong Z(\operatorname{Aut}Z(K))$.

**(2a) $Z(K)\cong C_{p^a}$.** Suppose $Z(L)$ is not a $p$-group. Then (1) applies with $p$ odd.
$U:=\operatorname{Aut}C_{p^a}\cong(\mathbb Z/p^a)^\times$ is cyclic of order $p^{a-1}(p-1)$, and
$L\cong M\times U$ with $M=\operatorname{Aut}N$, $Z(M)=1$ (F3), $Z(L)=U$.

We bound $Z(\operatorname{Aut}L)$. For $\gamma\in Z(\operatorname{Aut}L)$, $\gamma$ preserves the
characteristic subgroup $U=Z(L)$; let $\Phi(\gamma)=\gamma|_U\in\operatorname{Aut}U$. $\Phi$ is a
homomorphism. If $\gamma\in\ker\Phi$, then by (F2) $\gamma(m)=m\,f(m)$ with
$f\in\operatorname{Hom}(M,U)$, and $\gamma$ is determined by $f$ (it is the identity on $U$ and
$L=MU$). $\gamma$ commutes with $\delta=\mathrm{id}_M\times(u\mapsto u^{-1})\in\operatorname{Aut}L$,
which gives $f(m)^{-1}=f(m)$. Writing $U[2]=\{u\in U:u^2=1\}$, the map
$\gamma\mapsto f$ embeds $\ker\Phi$ in $\operatorname{Hom}(M,U[2])$ **as a group**:
composition corresponds to pointwise multiplication since every kernel element fixes $U$.
Thus $\ker\Phi$ is a 2-group.

Hence, with $p$ odd,
$a=v_p|Z(K)|=v_p|Z(\operatorname{Aut}L)|\le v_p|\operatorname{Aut}U|=v_p\big(\varphi(p^{a-1})\varphi(p-1)\big)=\max(a-2,0)$.
Here $p\nmid\varphi(p-1)$ since $1\le\varphi(p-1)<p$. This is a
contradiction. So $Z(L)$ is a $p$-group, nontrivial by (1).

**(2b) $|Z(K)|=p^2$.** The cyclic case is (2a). Let $Z(K)\cong C_p\times C_p$ and suppose $Z(L)$
is not a $p$-group. By (1), $Z(L)\cong Z(\operatorname{Aut}(C_p^2))=Z(GL_2(p))\cong C_{p-1}$. This
contradicts $p\mid|Z(L)|$ from (1).

**Rest of (2).** By (F1), $|\operatorname{Out}K||\operatorname{Out}L|=|Z(K)||Z(L)|$ is a power of $p$,
so both outer groups are $p$-groups. From $|L|=|K||\operatorname{Out}K|/|Z(K)|$ we get
$|L|_{p'}=|K|_{p'}$. If one of $K,L$ is nilpotent, so is the other (O1). A nilpotent group whose
centre is a $p$-group is a $p$-group: each nontrivial Sylow subgroup contributes its nontrivial
centre to the centre.

**(3) $Z(K)\cong C_{pq}$, $p<q$.** By Corollary T the largest prime of $|Z(K)||Z(L)|$ is $q$
($q\mid|Z(K)|$, and it must divide $|Z(K)|$). So $q\mid|Z(L)|$ and all primes of $Z(L)$ are
$\le q$. Suppose $r\in\pi(Z(L))\setminus\{p,q\}$, and apply Lemma S to $K$ with $\alpha$ of order
$r$. Then $K=N\times E$, $E=[Z(K),\alpha]\neq1$, $Z(N)=C_{Z(K)}(\alpha)$, and $|E|$, $|Z(N)|$ are
coprime. Three cases:

* $E=C_{pq}$. Then $Z(N)=1$, and
  $Z(L)\cong Z(\operatorname{Aut}C_{pq})\cong C_{p-1}\times C_{q-1}$ by Lemma S(v) and (F3).
  So $q\nmid|Z(L)|$. Contradiction.
* $E=C_q$, $Z(N)=C_p$. Then $Z(L)\cong Z(\operatorname{Aut}N)\times C_{q-1}$, so
  $q\mid|Z(\operatorname{Aut}N)|$. But by (S') for $N$,
  $\pi(Z(\operatorname{Aut}N))\subseteq\{p\}\cup\pi(p-1)$, all primes $\le p<q$. Contradiction.
* $E=C_p$, $Z(N)=C_q$. By Lemma S(vi), $r\mid p-1$, so $p\ge3$ and $pq$ is odd. Also
  $L\cong\operatorname{Aut}N\times C_{p-1}$ and $Z(L)\cong Z(\operatorname{Aut}N)\times C_{p-1}$.
  - *If $p\mid|Z(L)|$:* then $p\mid|Z(\operatorname{Aut}N)|$ and $p\nmid|Z(N)|=q$. Lemma S for $N$
    (with an element of order $p$) gives $N=N_0\times C_q$ with $Z(N_0)=1$ and
    $\operatorname{Aut}N=\operatorname{Aut}N_0\times\operatorname{Aut}C_q$. Hence
    $Z(\operatorname{Aut}N)\cong C_{q-1}$ and $Z(L)\cong C_{q-1}\times C_{p-1}$, which is prime to $q$.
    Contradiction.
  - *If $p\nmid|Z(L)|$:* $Z(\operatorname{Aut}L)\cong Z(K)$ contains $\alpha'$ of order $p$. Lemma S
    for $L$ and $\alpha'$ gives $L=N'\times E'$ with $E'\ne1$ and
    $Z(\operatorname{Aut}L)=Z(\operatorname{Aut}N')\times Z(\operatorname{Aut}E')$. Every prime $s$ of
    $|E'|$ satisfies $p\mid s-1$, so $s$ is odd ($p\ge3$). Thus $|E'|$ is odd and $>1$, and by (F6)
    inversion on $E'$ gives an element of order 2 in $Z(\operatorname{Aut}L)\cong C_{pq}$, which
    has odd order. Contradiction.

So $\pi(Z(L))\subseteq\{p,q\}$ and $q\mid|Z(L)|$. The remaining statements follow from (F1)
exactly as in (2). $\square$

### 5. Proof of Corollary C (reduction to finite checks)

Suppose $\{K,L\}$ is a 2-cycle of type (2) or (3) with $K\not\cong L$, and $G\in\{K,L\}$
has order $n\le511$ with $n\notin\{256,384\}$. Write $P=\operatorname{Aut}G$ and $s=|P|$.

If $|\operatorname{Aut}G|\le511$, both members have order $\le511$. The exhaustive census
(`LEARNINGS.md`: no nonconstant Aut-cycle has all members of order $\le511$) excludes this unless
$K\cong L$, contrary to hypothesis. So $s>511$.

The centre of $K$ is nontrivial by hypothesis and that of $L$ by Corollary T, so
$Z(G)\ne1$. In particular $n>1$. If $G$ were cyclic then $s=\varphi(n)<n\le511$,
contradicting $s>511$. Thus neither a centreless nor a cyclic group is lost by the census
filter in this range. With $Z=Z(G)$,
$h=|\operatorname{Hom}(G^{ab},Z)|$, $o=|\operatorname{Out}G|=s|Z|/n$ and $c=|Z(\operatorname{Aut}G)|$,
Theorem A and (F1), (F2) give the following:

* **(P)** $\pi(|Z|\,o)$ has at most two primes.
* **(H)** $s/n\le c\le h$, because $|\operatorname{Out}(\operatorname{Aut}G)|=nc/s\ge1$.
* **Roles.** Either $G=K$, or $G=L$ with $Z(\operatorname{Aut}G)\cong Z(K)$.
  - In type (2): $Z$ is a $p$-group, $o$ and $nc/s$ are $p$-powers, and $c$ is a $p$-power;
    when $G=L$, $Z(\operatorname{Aut}G)$ is cyclic or of order $p^2$.
  - In type (3): $Z$ is a $\{p,q\}$-group with $q\mid|Z|$; $o$, $c$ and $nc/s$ are
    $\{p,q\}$-numbers; and either $|Z|=pq$, or $Z(\operatorname{Aut}G)\cong C_{pq}$.
* **(G)** If $G$ is a $p$-group and $c$ is a $p$-power, then $P$ is a $p$-group:
  it is nilpotent by O1, and its centre is a $p$-group. If $P$ is nonabelian, Gaschütz
  gives $n=|\operatorname{Aut}P|\ge p\,s/c$. If $P$ is abelian, $s=c$, and the same
  inequality reduces to $n\ge p$, true since $G$ is a nontrivial $p$-group.
* **(F)** O1: $|G/F(G)|=|P/F(P)|$ and $|O_\ell(P)||Z|_\ell=|O_\ell(G)|\,o_\ell$ for all $\ell$.
* **(I)** $|P|\cdot|\operatorname{Hom}(P/(P'Z(P)),Z(P))|/|Z_2(P)|$ divides $n=|\operatorname{Aut}P|$,
  where $Z_2(P)$ is the preimage of $Z(P/Z(P))$ and $P'$ is the derived subgroup.
  Proof: for $f\in\operatorname{Hom}(P,Z(P))$ with $f(Z(P))=1$, $\theta_f(x)=xf(x)$ is an endomorphism
  ($f(x)$ central) and injective ($xf(x)=1\Rightarrow x\in Z(P)\Rightarrow f(x)=1\Rightarrow x=1$), so an
  automorphism; $\theta_g\theta_f(x)=xf(x)g(x)g(f(x))=xf(x)g(x)$, so $A_0=\{\theta_f\}\cong
  \operatorname{Hom}(P/(P'Z(P)),Z(P))$ is a subgroup. Each $\theta_f$ is a central automorphism
  ($x^{-1}\theta_f(x)\in Z(P)$), hence centralises $\operatorname{Inn}P$, so $\operatorname{Inn}(P)A_0$ is a
  subgroup of order $|\operatorname{Inn}P||A_0|/|\operatorname{Inn}P\cap A_0|$. An inner automorphism
  $\iota_x$ is a central automorphism iff $x\in Z_2(P)$. In that case
  $g\mapsto g^{-1}\iota_x(g)$ is a homomorphism killing $Z(P)$ by (F2) and the fact
  that inner automorphisms fix $Z(P)$. Thus $\operatorname{Inn}P\cap A_0\cong Z_2(P)/Z(P)$.
  Lagrange gives the claim.
* **(A)** $|\operatorname{Aut}P|=n$.

The scripts apply these necessary conditions in stages (§ Computational checks). In particular,
the stage-2 factor $m=p$ is used for the prime-power cases when $G$ is nilpotent and $Z$
is a $p$-group: then $G$ is a $p$-group and (G) gives $cn\ge ps$. For the $pq$ cases
the filter only requires $cn\ge s$. In the $G=L$ role, possible values of $c$ are tested
before computing the actual centre. For type (2), it suffices to enumerate $p^a\le h$
with $a\ge1$ (including $a=2$ regardless of cyclicity), and for type (3) to try $pq\le h$
with $q\mid |Z|$ and $p<q$ prime. For $G=K$ the upper bound $h$ alone can be used in
place of $c$ in the inequality. The stage-3 script accepts the union of the numerical
role tests; it need not enforce that the same role passed stage 2. This can retain extras
but cannot reject a genuine member.

## Computational checks

All scripts and outputs are in this directory (`aletheia\g11`). GAP 4.16.1 was run as
`bash.exe --login -c "timeout -s KILL <T> /opt/gap-4.16.1/gap -q -b -o 8g <script> < /dev/null"`,
with drivers `O4_checkK_run<p>.g` that set `PART`, `NPARTS`, `OUTFILE` (and `SKIP := [256, 384]`
for stage 3) and then `Read` the main script. Python runs as `py -X utf8 <script>`.

**Verification of the lemmas.**

* `O4_check2.g` → `O4_check2.out`. Lemma S: the 1168 groups of order 2..127 with $Z\ne1$
  and $|\operatorname{Aut}|\le10^7$ satisfy (S') (4 above the cap skipped). For each of the
  255 pairs $(G,r)$ with $r$ prime, $r\nmid|Z|$ and $r\mid |Z(\operatorname{Aut}G)|$, one
  element $\alpha\in Z(\operatorname{Aut}G)$ of order $r$ passed the splitting tests
  ($G=N\times E$, $Z(N)=C$, coprimality, $\operatorname{Hom}(N,E)=1$,
  fixed-point-freeness, $|\operatorname{Aut}G|=|\operatorname{Aut}N||\operatorname{Aut}E|$):
  `failures [ ]`. Lemma Z: the prime-divisibility test passed for 505 abelian prime-power
  groups of order $\le2187$ with automorphism order $\le10^8$: `failures [ ]`.
  Sanity example: $C_2^2\times S_3$ has $|Z|=4$ and $|Z(\operatorname{Aut}G)|=1$.
* `O4_check7.g` → `O4_check7.out`. Test (I) holds for all 1553 groups of order 2..150 except 128,
  i.e. $|P||\operatorname{Hom}(P/(P'Z(P)),Z(P))|/|Z_2(P)|$ divides $|\operatorname{Aut}P|$:
  `failures [ ]`.

**Corollary C pipeline** (each stage only discards groups violating a condition proved in §5).

| stage | script → output | condition | survivors |
|---|---|---|---|
| 0 | `O4_extract.py` → `O4_all.txt`, `O4_extract.out` | census (`search\out`): non-cyclic, $Z\ne1$, $n\le511$, $s=\lvert\operatorname{Aut}G\rvert>511$ | 90,038 |
| 1 | `O4_check1.g` → `O4_check1_p0..3.out` | (P), (H) with $h=\lvert\operatorname{Hom}(G^{ab},Z)\rvert$ | 84,755 |
| 2 | `O4_check3.g` → `O4_check3_p0..2.out`; `O4_filter.py` → `O4_stage2.txt`, `O4_filter.out` | arithmetic role conditions (K, Kpq, La, Lpq; Gaschütz factor for $p$-groups) | 76,160 (of which 53,015 of order 256, 16,778 of order 384, **6,367 other**) |
| 3 | `O4_check4.g` → `O4_check4_p0..3.out` (orders 256, 384 skipped) | role conditions on $c=\lvert Z(\operatorname{Aut}G)\rvert$ | 3,484 of 6,367 |
| 4 | `O4_check6.g` → `O4_check6_p0..3.out`; `O4_summary.py` → `O4_summary.out`, `O4_residual.txt` | (G) Gaschütz: 340 fail; (F) O1: 1,122 fail; (I): 1,819 fail; (A) $\lvert\operatorname{Aut}(\operatorname{Aut}G)\rvert\ne n$: 203 fail | **0** |

`O4_summary.out`:
```
stage-3 survivors: 3484 decided by stage 4: 3484 {'Gaschuetz': 340, '|Aut Aut G| != n': 203, 'I': 1819, 'O1': 1122}
rows with |Aut(Aut G)| = n: []
residual: 0 by order: []
```
`O4_residual.txt` is empty. The original stage 4 ran as three interleaved parts plus one part in reverse order
(`REVERSE := true`). Some rows were therefore decided twice; all duplicate decisions agree, and the
runs were stopped once every row was decided (`O4_summary.py` checks coverage).
`O4_check5.g` is the earlier stage-4 version without (I). It was too slow on order 128 and was
superseded; its partial outputs `O4_check5_p0,1.out` agree with stage 4.

Row formats: stage 3 `n i s c survives?`; stage 4
`n i s c gaschuetz-ok (- | O1-fails | I-fails <|Inn P A0|> | |Aut Aut G|) order-return?`.

**Revision rerun (`O4_rev_checks.out`).** I reran `O4_extract.py` against all 92,804 census
IDs. Among the 1,534 recorded edges with both orders at most 511 there was no pair of
opposite edges between distinct IDs. I reran the GAP stages with `timeout -s KILL 900`
per process, retaining the original inputs for each stage and comparing the fresh output
rows with the original ones as sets. For `O4_check1.g` and `O4_check3.g` I partitioned the
two exceptional orders into two parts and the remaining orders into three; for `O4_check4.g`
and `O4_check6.g` I used six disjoint parts (`NPARTS := 6`, `PART := 0` through `5`, no
reverse pass), still skipping orders 256 and 384 at stage 3. Every part reached `DONE`.
All four sets matched, including all 3,484 individual stage-4 decisions. The fresh stage 4
had neither duplicates nor omissions; the 279 duplicate rows in the original were identical.

The largest $h$ over all stage-1 survivors was $134\,217\,728=2^{27}$. Thus the exponent
limit 39 in `O4_filter.py` cannot truncate any admissible $c=p^a\le h$. Replaying the
filter on the fresh invariant rows with `range(1, h.bit_length() + 1)` instead gave the
same 76,160 rows including role labels. `O4_summary.py` on the fresh stage-3 and stage-4
rows gave zero hits and zero residual rows. The rerun of `O4v_audit.py` also matched.

`O4_check2.g`, `O4_check7.g`, `O4v_lemmas.g` and `O4v_spot2.g` all reproduced their
original logs. In particular the stricter checks included preservation of the two factors
and the divisibility for **every** prime of $|E|$ in 91 splittings through order 64, and
fixed-point-freeness and divisibility for 354 relevant prime-order central elements across
86 tested abelian prime-power groups through order 128. All passed.

## Relevance

* **Generalises O3.** O3 handled prime centres. Theorem A(1) gives a splitting condition for
  general $p$-group centres. In the cases of A(2) and A(3) (cyclic prime-power order or order
  $p^2$, respectively order $pq$), the outer automorphism groups are forced to be $p$-groups (resp.
  $\{p,q\}$-groups) with $|\operatorname{Out}K||\operatorname{Out}L|=|Z(K)||Z(L)|$, and the members agree
  away from $p$ (resp. $\{p,q\}$).
* **New tools valid for every cycle, of any length.**
  - Lemma S: an element of $Z(\operatorname{Aut}G)$ of prime order not dividing $|Z(G)|$
    splits off a direct abelian factor and splits $\operatorname{Aut}$.
  - Corollary T: prime transfer. The largest prime dividing any centre on a cycle divides every
    centre, so the centres of a counterexample all share a common largest prime.
  These sharpen the O1 bookkeeping. Each member of a nontrivial cycle with non-trivial centre is
  constrained by (S'), and the cheap test (I) gives a practical necessary condition
  $|P||\operatorname{Hom}(P/(P'Z(P)),Z(P))|/|Z_2(P)|\ \big|\ |\operatorname{Aut}P|$ on any member $P$.
* **Computation.** Corollary C excludes all members of order $\le511$ except orders 256 and 384 for
  these 2-cycles. For those two orders the stage-2 candidate lists (in `O4_stage2.txt`) are the
  explicit remaining work. These are computer-assisted exclusions using GAP, SmallGroups
  and the recorded census, not a Lean certificate or a resolution of MO 27861.

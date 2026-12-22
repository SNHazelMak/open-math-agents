# MO 163306 — Round 3, NO track, draft 2

**Status: partial disproof (no_proof for the full question).** Sub-cases **(i) and (ii) are closed completely**.
Consequently every witness has $|P'|\ge16$, and if $|M'|=4$ then $M'\ne N'$. A new general obstruction
(Proposition E) holds in every witness, with no hypothesis on $P'$ or on the class: no involution of the coset
$C(2,0)$ centralizes $M$. As a further consequence, no witness has $P$ of class 2 with $M'$ elementary abelian.
Sub-cases (iii) and (iv) remain open outside these exclusions; §7 states exactly what is missing.

The closure of (i) and (ii) follows the suggestions in `review_1.md` (issues 1 and 2). I re-proved every step
below and generalised the central-involution argument from "central in $P$" to "centralizes $M$".

## 0. Notation and imported results

Notation is that of `r2_no/draft_2.md`. Here $D=M\cap N$, $K=M\Phi(P)$, and $P/D\cong\mathbb Z/4\times V$ with
$V=\mathbb F_2^2$. $C(s,v)$ is the $D$-coset over $(s,v)$; $M=\bigcup_vC(0,v)$, $N=C(0,0)\cup C(1,0)\cup C(2,0)\cup C(3,0)$,
$K=\bigcup_{v}\big(C(0,v)\cup C(2,v)\big)$, $N\cap K=D\cup C(2,0)$, and for $v\in V\setminus0$,
$G_v=\bigcup_{s,\;w\in\{0,v\}}C(s,w)$. Fix $t\in N\setminus K$ with $N=\langle D,t\rangle$ and lifts
$u_v\in C(0,v)$. Then $G_v=\langle D,t,u_v\rangle$ and $M=\langle D,u_{v_1},u_{v_2}\rangle$ for a basis $v_1,v_2$.
$I(X)=\#\{x\in X:x^2=1\}$ (the identity included). $[a,b]=a^{-1}b^{-1}ab$. A *witness* is a Case-2 configuration with
$M\cong N$ and $G_1\cong G_2\cong G_3$ (Theorem 4 of round 1 excludes Case 1).

Imported (proved and verified in earlier rounds; not re-proved): Lemma A / Lemma 1 of r2 (odd cosets $C(\pm1,v)$
square into $C(2,0)$, so contain no involutions); Theorems 4, B, C; Lemma 9 ($R:=M'N'\le D$, $[D,P]\le R$,
$K'\le R$, $P'/R$ elementary abelian of order $\le4$); Corollary 11 (r1); Lemma 2 (r2, class-2 power map);
Lemma 3, Propositions 4–5, **Lemma 10 (Descent, with possibly different functors $\Theta$ on $M,N$ and $\Psi$ on the
$G_i$)**, Theorems 7, 11, 12 of `r2_no/draft_2.md`; verifier restrictions A and B of `r2_no/review_2.md`.

For a group $X$ put $T(X)=\langle x\in X:x^2=1\rangle$. Then $X\mapsto T(X)$ and $X\mapsto T(X)'$ are subgroup functors
in the sense of Lemma 10 (every isomorphism maps involutions to involutions).

## 1. Two tools

**Lemma 1 (Step A transfer).** Let $P$ be a witness with $R=M'N'\le Z(P)$ and $\exp R\le2$. Then (1) some
involution of $P$ lies outside $N$; (2) there is $t\in N\setminus K$ with $t^4=1$; such $t$ has order exactly 4,
$N=\langle D,t\rangle$, and $t^2$ is an involution in $C(2,0)$.

*Proof.* This is Step A of Theorem 11 (`r2_no/draft_2.md` §5), whose proof uses only $R\le Z(P)$, $\exp R\le2$,
$I(M)=I(N)$, $c_2(M)=c_2(N)$ and $I(G_v)$, $c_2(G_v)$ independent of $v$; the hypothesis $|N'|=2$ is not used.
(1) is Corollary 11 (r1), as $R\le Z(K)$ and $\exp R=2$ force $m=1$. By Lemma 9, $K'\le R$, so $S=\{x\in K:x^4=1\}$
is a subgroup by Lemma 2 (r2). The involution counts give $SD=K$ (the two-subcase argument of Step A), so each
$D$-coset of $K$ meets $S$ in $|S\cap D|$ elements; then $c_2(M)=4|S\cap D|$ while the even part of $N$
contributes $2|S\cap D|$, and $c_2(M)=c_2(N)$ yields $t\in C(1,0)\cup C(3,0)$ with $t^4=1$. By Lemma A, $t^2\ne1$,
and $t^2\in C(2,0)$ because $t$ maps to an element of order 4 in $\mathbb Z/4\times0$. $\square$

(The "trap" part of the old Lemma 1(3) is now subsumed by Proposition E.)

**Lemma 2 (linear dichotomy).** Let $\lambda:V\to A$ be a homomorphism to an abelian group and $\iota$ an
isomorphism invariant of groups such that $\iota(G_v)$ takes one value if $\lambda(v)=0$ and a different value if
$\lambda(v)\ne0$. If the $G_v$ are isomorphic, then $\lambda=0$ or $\lambda$ is injective; if $|A|=2$, then
$\lambda=0$.

*Proof.* $\ker\lambda\in\{V,\text{a line},0\}$; a rank-one $\lambda$ vanishes on exactly one of the three lines,
giving unequal $\iota(G_v)$. Injectivity needs $|A|\ge4$. $\square$

## 2. The involution obstruction

**Proposition E.** In a witness, no involution $z\in C(2,0)$ centralizes $M$. In particular there is no central
involution of $P$ in $C(2,0)$.

*Proof.* Suppose witnesses with such a $z$ exist, and choose one, $P$, of least order among them.

*Step 1: structure.* As $z\notin M$, $|K:M|=2$, $z$ has order 2 and centralizes $M$, we get $K=M\times\langle z\rangle$.
Since $z\in N$ centralizes $D\le M$, also $N\cap K=D\cup zD=D\times\langle z\rangle$. Note $C(2,w)=zC(0,w)$ for all
$w\in V$, and for $x\in M$: $(zx)^2=z^2x^2=x^2$.

*Step 2: $T$.* All involutions of $P$ lie in $K$ (Lemma A), and the involutions of $K=M\times\langle z\rangle$ are the
elements $xz^e\ne1$ with $x\in M$, $x^2=1$. Hence $T(P)=T(K)=T(M)\times\langle z\rangle$. Likewise all involutions
of $N$ lie in $N\cap K=D\times\langle z\rangle$, so $T(N)=T(D)\times\langle z\rangle$. Since $z$ is central in these
direct products, $T(P)'=T(M)'$ and $T(N)'=T(D)'$. Now $T(D)'\le T(M)'$ and $|T(M)'|=|T(N)'|$ (as $M\cong N$), so
$$L:=T(D)'=T(M)'=T(N)'=T(P)'.$$
For each $v$, $N\le G_v\le P$ gives $T(N)'\le T(G_v)'\le T(P)'$, hence $T(G_v)'=L$.

*Step 3: $L\ne1$.* Put $a_w=I(C(0,w))$, so $a_0=I(D)\ge1$. By Step 1, $I(C(2,w))=a_w$, and the odd cosets contain no
involutions. Therefore $I(N)=2a_0$, $I(M)=a_0+a_{v_1}+a_{v_2}+a_{v_3}$ and $I(G_v)=2a_0+2a_v$. From
$I(G_v)$ constant, $a_v=\alpha$ for all $v\ne0$; from $I(M)=I(N)$, $a_0=3\alpha$. So $3\mid I(D)\ge1$. If $L=1$,
then $T(D)$ is abelian and generated by elements of order $\le2$, hence elementary abelian; so
$\{x\in D:x^2=1\}=T(D)$ and $I(D)=|T(D)|$ is a power of 2, contradicting $3\mid I(D)$. Hence $L\ne1$.

*Step 4: descent.* Lemma 10 with $\Theta=\Psi=T(\cdot)'$ shows that $\bar P=P/L$ is a witness with kernels $M/L$,
$N/L$ and overgroups $G_v/L$. Since $L\le D$, its intersection is $\bar D=D/L$, its $\bar K=K/L$, and the image
$\bar z=zL$ satisfies: $\bar z\ne1$ (as $z\notin D\supseteq L$), $\bar z^2=1$, $\bar z\in(\bar N\cap\bar K)\setminus\bar D$
(the coset $\bar C(2,0)$ of $\bar P$), and $\bar z$ centralizes $\bar M$. As $|\bar P|<|P|$, this contradicts the
minimality of $P$. $\square$

*Remarks.* (a) Only $z^2=1$, $z\in C(2,0)$ and $[z,M]=1$ are used; $z$ need not commute with $t$ or lie in $Z(P)$.
(b) Step 2 needs $[z,M]=1$ to get $T(P)=T(M)\times\langle z\rangle$, and Step 3 needs it for $(zx)^2=x^2$ on all of
$M$; the weaker $[z,D]=1$ would not suffice for either. (c) The previous draft's "trap" (old Lemma 1(3)) is the
special case of Step 3.

## 3. Sub-case (ii) is impossible: $M'=N'=F\cong C_2^2$

By restriction A (`r2_no/review_2.md`), $F\le Z(P)$, every $G_v'\cong C_2^3$, $P'\cong C_2^4$, and $M,N$ have class 2.
By Lemma 3 and Proposition 4 (r2), $G_v'=F\times\langle q(v)\rangle$ with $q(v)=[t,u_v]\notin F$.

**Theorem 3.** In sub-case (ii), every $G_v$ has class 2, $\exp G_v'=2$, and $x^2\in Z(P)$ for every $x\in N$.

*Proof.* Since $F$ is central, $\gamma_3(G_v)=[G_v',G_v]$ is generated by the $[q(v),g]$, so $\gamma_3(G_v)=1$ iff
$q(v)\in Z(G_v)$, and an element $fq(v)^\varepsilon$ ($f\in F$) of $G_v'$ is central in $G_v$ iff $\varepsilon=0$ or
$q(v)\in Z(G_v)$. Hence $Z(G_v)\cap G_v'$ equals $G_v'$ if $\gamma_3(G_v)=1$ and equals $F$ otherwise. The orders
$|\gamma_3(G_v)|$ agree. If all are nontrivial, the functor $\Psi(X)=Z(X)\cap X'$ gives $\Psi(G_v)=F$ for all $v$,
so every isomorphism $G_v\to G_w$ maps $F$ to $F$, contradicting Proposition 5. So every $G_v$ has class 2
($G_v'\ne1$ by Theorem B) and $\exp G_v'=2$. By Lemma 2 (r2), squares in $G_v$ are central in $G_v$. For $x\in N$,
$x\in G_v$ for all $v$, so $x^2$ centralizes $\bigcup_vG_v=P$. $\square$

**Corollary 3a. Sub-case (ii) contains no witness.** *Proof.* $R=F$ is central of exponent 2, so Lemma 1 gives
$t\in N\setminus K$ with $t^2$ an involution in $C(2,0)$; by Theorem 3, $t^2\in Z(P)$. This contradicts
Proposition E. $\square$

(The commutator-form analysis of draft 1, Lemma 5 and Remark 4, is no longer needed and is withdrawn from the
argument. For the record, review issue 3 is correct: in this regime $q(v)\in P'\cong C_2^4$, so the polar term
$[q(v),q(w)]$ is trivial, and $[q(v),D]=1$ already follows from $t$-conjugation of $[d,u_v]\in F$.)

## 4. Sub-case (i) is impossible: $|P'|=8$, $P'\cong C_2^3$, $H=M'\ne F=N'$ Klein four

Put $J=H\cap F$ (order 2, central). By Theorem 12(4), $M,N$ have class 2 and $P$ has class $\le3$; also $P'=HF=R$.

### 4.1 Class 2

**Corollary 4a.** No witness in (i) has class 2. *Proof.* $R=P'$ is central of exponent 2, so Lemma 1 gives
$t\in N\setminus K$ with $z=t^2$ an involution in $C(2,0)$. In class 2 with $\exp P'=2$, $[t^2,y]=[t,y]^2=1$ for all
$y$, so $z\in Z(P)$, contradicting Proposition E. $\square$

### 4.2 Class 3

By restriction B, every $G_v'=P'$, every $\gamma_3(G_v)=J$, and $[H,N]=J$.

**Theorem 6.** In (i) with $P$ of class 3: (1) $t$ acts on $H$ as an involutory automorphism with $[h,t]=1$ iff
$h\in J$; (2) $F\le Z(P)$.

*Proof.* (1) $[H,D]=1$ since $H=M'\le Z(M)$ and $D\le M$. For $h\in H$ the map $n\mapsto[h,n]$ on $N$ takes values in
$[H,N]=J\le Z(P)$, hence is a homomorphism ($[h,n_1n_2]=[h,n_2][h,n_1]^{n_2}$), and it kills $D$. So
$J=[H,N]$ is generated by the $[h,t]$, and $t$ induces a nonidentity automorphism $\sigma$ of $H\cong C_2^2$ with
$(\sigma-1)H\le J$. Hence $\sigma-1$ has rank one with image $J$, and its kernel is a line. $J$ is normal of order 2,
hence fixed, so $\ker(\sigma-1)=J$.

(2) Fix $f_0\in F\setminus J$ and define $\lambda(v)=[f_0,u_v]$. Here $[f_0,u_v]\in[G_v',G_v]=\gamma_3(G_v)=J$
(central); $[F,D]\le[N',N]=1$ as $N$ has class 2. Therefore $[f_0,u_vd]=[f_0,d][f_0,u_v]^d=[f_0,u_v]$, so $\lambda$ is
well defined on $V=M/D$, and $[f_0,uu']=[f_0,u'][f_0,u]^{u'}=[f_0,u][f_0,u']$ makes it additive. Now let
$x=hf\in G_v'=P'$ with $h\in H$, $f\in F$. Using $[H,D]=[F,D]=1$, $[F,t]=1$ ($F\le Z(N)$), $[H,u_v]=1$ ($H\le Z(M)$)
and centrality of $J$: $[x,d]=1$, $[x,t]=[h,t]$, $[x,u_v]=[f,u_v]$. Since $G_v=\langle D,t,u_v\rangle$, by (1)
$x\in Z(G_v)$ iff $h\in J$ and $[f,u_v]=1$. With $F=J\langle f_0\rangle$, this gives $Z(G_v)\cap G_v'=F$ (order 4)
if $\lambda(v)=1$ and $=J$ (order 2) otherwise. Lemma 2 with $A=J$ of order 2 gives $\lambda=0$, i.e. $[F,M]=1$.
With $[F,N]=1$ and $P=MN$, $F\le Z(P)$. $\square$

**Corollary 4b.** No witness in (i) has class 3. *Proof.* By Theorem 6(2), $P'=HF\le Z(M)$ (as $H\le Z(M)$ and $F$ is
central). For $n\in N$ and $m_1,m_2\in M$, $c_i:=[m_i,n]\in P'\le Z(M)$ and $c_i\in M$, so
$[m_1,m_2]^n=[m_1c_1,m_2c_2]=[m_1,m_2]$. Thus $N$ centralizes $H=M'$, i.e. $[H,N]=1$, contradicting
restriction B ($[H,N]=J\ne1$). $\square$

So sub-case (i) is empty. (Draft 1's Propositions 7 and 8 are superseded and withdrawn. Regarding review issue 4:
the implication (b)⇒(a) there was not justified as written; it is moot now.)

**Corollary 4c (consolidated).** Every witness satisfies $4\le|M'|=|N'|$, $|P'|\ge16$, and if $|M'|=4$ then
$M'\ne N'$. *Proof.* Theorem 11 gives $|M'|\ge4$; $|P'|>|M'|$ (Theorem B). If $|P'|=8$ we are in (i) by
Theorem 12, which is empty. If $|M'|=4$ and $M'=N'$, Theorem 12 makes $M'$ noncyclic, i.e. sub-case (ii), which is
empty. $\square$

## 5. Class 2 with elementary abelian derived kernels

**Theorem F.** No witness has $P$ of class 2 with $M'$ elementary abelian.

*Proof.* Since $M\cong N$, $N'$ is elementary abelian as well; in class 2 both are central, so $R=M'N'$ is central
of exponent $\le2$. Lemma 1 gives an involution outside $N$ and $t\in N\setminus K$ of order 4. As
$I(G_v)-I(N)$ is independent of $v$ and positive for some $v$, each $G_v\setminus N$ contains an involution $x_v$.
By Lemma A, $x_v\in K$, so $x_v\in C(0,v)\cup C(2,v)$, i.e. $x_v=t^{2e}u_vd$ with $e\in\{0,1\}$, $d\in D$. In class 2
commutators are central and bilinear, so
$$1=[t,x_v^2]=[t,x_v]^2=[t,t^{2e}]^2[t,u_v]^2[t,d]^2=[t,u_v]^2,$$
using $[t,d]\in N'$, $\exp N'\le2$. Hence $[t^2,u_v]=[t,u_v]^2=1$ for every $v$, and $[t^2,d]=[t,d]^2=1$. So $t^2$
centralizes $M=\langle D,u_{v_1},u_{v_2}\rangle$, and $t^2$ is an involution in $C(2,0)$, contradicting
Proposition E. $\square$

Theorem F contains Corollary 4a and applies to (iii) and (iv) whenever $P$ has class 2 (note that $P'$ itself may
have exponent 4 here: only the kernels' derived groups must be elementary).

## 6. The remaining obstruction in the central elementary regime

**Corollary G.** Let $P$ be a witness with $R=M'N'\le Z(P)$ and $\exp R\le2$ (any class of $P$). For every
$t\in N\setminus K$ with $t^4=1$ (such $t$ exist by Lemma 1), the map
$$\beta_t:V=M/D\to R,\qquad \beta_t(uD)=[t^2,u]$$
is a well-defined nonzero homomorphism. Moreover, writing $c_v=[u_v,t]$, we have $c_v\in D$ and
$\beta_t(v)=c_v^2[c_v,t]$.

*Proof.* $t^2,u\in K$ and $K'\le R$ is central, so $u\mapsto[t^2,u]$ is a homomorphism on $M$
($[t^2,uu']=[t^2,u'][t^2,u]^{u'}$). It kills $D$: $[t^2,d]=[t,d]^t[t,d]=[t,d]^2=1$ since $[t,d]\in N'\le R$. If
$\beta_t=0$ then $t^2$ is an involution in $C(2,0)$ centralizing $M$, contradicting Proposition E. For the formula:
$c_v\in[N,M]\le N\cap M=D$, and in $P/R$ the subgroup $D/R$ is central ($[D,P]\le R$), so $c_v^t=c_v[c_v,t]$ with
$[c_v,t]\in R$. Then $u_v^t=u_vc_v$ and $u_v^{t^2}=(u_vc_v)^t=u_vc_vc_v^t=u_vc_v^2[c_v,t]$, so
$[u_v,t^2]=c_v^2[c_v,t]$. This lies in $K'\le R$, which has exponent $\le2$, so
$\beta_t(v)=[u_v,t^2]^{-1}=c_v^2[c_v,t]$. $\square$

Thus, in this regime, closing the case amounts to showing $\beta_t=0$ for one admissible $t$. In class 2 this is
Theorem F. In class 3 I could not find an isomorphism invariant of $G_v$ detecting $\beta_t(v)=0$ (which is
equivalent to $t^2\in Z(G_v)$); a Lemma-2 argument with such an invariant would reduce to $\beta_t$ injective,
needing $|R|\ge4$.

## 7. Computer checks (GAP 4.16.1)

Finite checks are sanity tests only; every claim above has a hand proof.

* `check_draft_2.g` (output `check_draft_2.out`) enumerates **all** Case-2 configurations $(P,M,N)$ (actual
  quotient maps, no isomorphism hypothesis) at orders 32 and 64, and at order 128 for IDs $1..400$ and
  $2000..2328$. For each configuration having an involution $z\in(N\cap K)\setminus D$ with $[z,M]=1$, it checks
  Steps 1–2 of Proposition E ($K=M\times\langle z\rangle$, $N\cap K=D\times\langle z\rangle$,
  $T(P)=T(M)\times\langle z\rangle$, $T(N)=T(D)\times\langle z\rangle$), the coset identity
  $I(C(2,w))=I(C(0,w))$ for all four $w$, and, whenever $|T(M)'|=|T(N)'|$, the equalities
  $T(M)'=T(N)'=T(D)'=T(G_v)'$ for all $v$. Results are in §7.1.
* `check_review_1_involutions.g` (reviewer) checks Proposition E's ingredients on two marked controls with $z$
  central: $\mathrm{SG}(256,26979)$ (kernels both $(64,196)$, common functor of order 2, overgroup involution
  counts $(24,48,24)$) and $\mathrm{SG}(128,2162)$ ($I(G_v)=(16,16,16)$, $I(D)=6$, kernels $(32,50)\ne(32,25)$).
  These are nonvacuous controls of the group-generation and functor steps, but neither satisfies all witness
  hypotheses, so they do not test the full antecedent.
* Draft 1's `check_r3.g` / `run_*.out` (scope corrected per review issue 6): it checked the $\gamma_3$ and
  $Z(G_v)\cap G_v'$ formulas, additivity of $A$, the polar identity of $B$ (with trivial polar term in all tested
  cases, so the nonzero-polar branch was not exercised), the Theorem 6(2) center formula on 32 class-3
  configurations in $\mathrm{SG}(256,14764)$, and the subgroup property of $S$ (Lemma 2 of r2) on 140
  configurations; 0 failures. It did not test the full witness consequences of Theorem 3. Lemma 2 (r2) needs
  class $\le2$ and $\exp X'\le2$; Lemma 2 of this draft (linear dichotomy) needs neither.

### 7.1 Results of `check_draft_2.g`

Counters are [Case-2 configurations, with a $z$ centralizing $M$, of which $z\notin Z(P)$, with
$|T(M)'|=|T(N)'|$]:

* order 32 (all IDs): $[400,352,0,336]$, 0 failures;
* order 64 (all IDs): cumulative $[7632,6464,176,5360]$, 0 failures (176 configurations with **non-central** $z$
  exercise the generalisation in Remark (a));
* order 128, IDs $1..400$: cumulative $[10784,6960,176,5840]$, 0 failures;
* order 128, IDs $2000..2328$: the 580-second cap was reached before this chunk finished; no failure was printed
  before the cap, but this chunk is **not** claimed as covered.

`check_draft_2_G.g` (output `check_draft_2_G.out`) tests Corollary G on every Case-2 configuration with $M'N'$
central of exponent $\le2$ and some $t\in N\setminus K$ with $t^4=1$: $c=[u,t]\in D$, $[t^2,u]=c^2[c,t]\in R$ on
generators $u$ of $M$, $[t^2,D]=1$, and $\beta_{td}=\beta_t\gamma_d$ for generators $d$ of $D$ with $(td)^4=1$.
Order 64 (all): 5664 configurations; order 128, IDs $1..300$: cumulative 6352; 0 failures. (No configuration is a
witness, so nonvanishing of $\beta_t$ is not tested.)

## 8. What is proved and what remains

**Proved (new, computer-free, building on rounds 1–2):**

1. Proposition E: in every witness, no involution of $C(2,0)$ centralizes $M$.
2. Sub-case (ii) is empty (Theorem 3 + Corollary 3a).
3. Sub-case (i) is empty (Corollaries 4a, 4b).
4. Hence every witness has $|P'|\ge16$, $|M'|=|N'|\ge4$, and $M'\ne N'$ when $|M'|=4$ (Corollary 4c).
5. Theorem F: no witness has $P$ of class 2 with $M'$ elementary abelian.
6. Corollary G: if $M'N'$ is central of exponent 2, then $[t^2,M]\ne1$ for every $t\in N\setminus K$ with $t^4=1$.

**Sub-cases closed:** (i) and (ii), completely. **Open:** (iii) $M'\ne N'$ of order 4 with $|P'|\ge16$, and (iv)
$|M'|\ge8$, in each case excluding class-2 $P$ with elementary $M'$ and any configuration with an involution of
$C(2,0)$ centralizing $M$. The smallest open shapes: (iii) with $M'\cong N'\cong C_2^2$ (or $C_4$), $M'\ne N'$,
$|P'|=16$; and the central-elementary regime of Corollary G with $P$ of class 3.

**What would close more.** (a) In the regime $M'N'\le Z(P)$, $\exp M'N'\le2$: an isomorphism invariant of $G_v$
that detects $\beta_t(v)=0$ (equivalently $t^2\in Z(G_v)$) would, by Lemma 2, force $\beta_t$ to be injective; one
would then need a separate argument against injective $\beta_t$. One route: for $d\in D$ with $(td)^4=1$, $td$ is again
admissible and $\beta_{td}=\beta_t+\gamma_d$ with $\gamma_d(v)=[d^2,u_v]$ (class-2 computation in $N$ and $K$), so
it would suffice to find such $d$ with $\gamma_d=\beta_t$. (b) For non-elementary or non-central derived kernels,
Lemma 1 (existence of an order-4 element of $N\setminus K$) is unavailable; an analogue of Step A based on
$c_k$ for larger $k$ is the natural next step, since Proposition E only needs *some* involution in $C(2,0)$
centralizing $M$.

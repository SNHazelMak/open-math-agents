# MO 163306 — Round 4, NO track, draft 1

**Status: partial disproof (no_proof for the full question).** The question is **not** settled here. This draft
proves two new things.

1. A general **union-squeeze principle** (Lemma 1). It produces a common canonical subgroup, and hence a Descent,
   from any *elementwise-defined* monotone functor whose value on $N$ has the same order as its value on $G_v$.
   Unconditional consequences: $d(G_v)\le d(N)$ and $d(P)\le d(N)+1$ in every witness (Corollary 2). In a witness
   of minimal order, $|\mho_k(N)|<|\mho_k(G_v)|$ whenever $\mho_k(P)\ne1$, and $|T_k(N)|<|T_k(G_v)|$ for all $k\ge1$
   (Corollary 3).
2. In the **central elementary regime** (CE: $R=M'N'\le Z(P)$ with $\exp R\le2$), exact power-map formulas on every
   $D$-coset (Lemmas 4–5), exact formulas for $\mho_2$ of $M,N,G_v,P$ (Proposition 6), and the reduction
   (Theorem 7). A CE witness of least order among CE witnesses is of one of two types:
   **($\alpha$)** $\exp P=4$, every $c_v:=[u_v,t]$ satisfies $c_v^2=1$, and $\beta_t(v)=[c_v,t]$; or
   **($\beta$)** $c_v^2\notin\mho_2(D)$ for every $v\ne0$, and then $\{x\in G_v:x^4\notin\mho_2(N)\}=C(1,v)\cup C(3,v)$.

Sub-cases (iii) and (iv) remain open, as does the class-3 CE case (now reduced to types $\alpha$ and $\beta$). §5 says
exactly what is missing. No isomorphism invariant of $G_v$ alone detecting $\beta_t(v)=0$ was found. The verifier of
round 3 showed that none exists on unmarked Case-2 configurations in general, so any such invariant must use witness
hypotheses.

## 0. Notation and imported results

Notation is as in `r3_no/draft_2.md`. $D=M\cap N$, $K=M\Phi(P)$, $P/D\cong\mathbb Z/4\times V$ with
$V=\mathbb F_2^2$, $C(s,w)$ is the $D$-coset over $(s,w)$, $M=\bigcup_wC(0,w)$,
$N=\bigcup_sC(s,0)$, $K=\bigcup_w(C(0,w)\cup C(2,w))$, $G_v=\bigcup_{s,\,w\in\{0,v\}}C(s,w)$ for
$v\in V\setminus0$. $u_w\in C(0,w)$ are fixed lifts ($u_0=1$). $I(X)=\#\{x\in X:x^2=1\}$ and
$c_k(X)=\#\{x\in X:x^{2^k}=1\}$ for subsets $X$. $\mho_k(X)=\langle x^{2^k}:x\in X\rangle$,
$T_k(X)=\langle x\in X:x^{2^k}=1\rangle$, $T=T_1$. $[a,b]=a^{-1}b^{-1}ab$, $a^b=b^{-1}ab$. A *witness* is a Case-2
configuration with $M\cong N$ and $G_1\cong G_2\cong G_3$ (Case 1 is impossible by Theorem 4 of round 1).

Imported (proved and verified earlier; not re-proved here):
- Lemma A: odd cosets $C(\pm1,w)$ contain no involutions.
- Lemma 9 (r1): $R:=M'N'\le D$, $[D,P]\le R$, $K'\le R$.
- **Lemma 10 (Descent, r2):** if $J\trianglelefteq P$ satisfies $J=\Theta(M)=\Theta(N)$ and $J=\Psi(G_v)$ for all
  $v$, with $\Theta,\Psi$ isomorphism-invariant subgroup functors, then $P/J$ (with $M/J,N/J,G_v/J$) is a witness.
  (Because $J\le M\cap N=D$, $P/J$ is again a Case-2 configuration with $\bar D=D/J$.)
- Lemma 1 of r3 (Step A transfer): in CE, there is $t\in N\setminus K$ with $t^4=1$, and $t^2$ is an involution in
  $C(2,0)$.
- Corollary G of r3: in CE, $\beta_t(v)=[t^2,u_v]$ defines a nonzero homomorphism $V\to R$, and
  $\beta_t(v)=c_v^2[c_v,t]$, where $c_v=[u_v,t]\in D$.
- r3 verifier (`r3_no/review_2.md`, "Further reduction"): in CE every $G_v$ has class 3, and $|P'|=4|R|$.

Standard facts used: in a 2-group $X$, $\Phi(X)=\mho_1(X)$ (Huppert, *Endliche Gruppen I*, III.3.14), so
$|X:\mho_1(X)|=2^{d(X)}$ (Burnside basis theorem). In a group of class $\le2$,
$(ab)^n=a^nb^n[b,a]^{\binom n2}$ (Huppert III.1.3).

## 1. The union-squeeze principle

Call a subgroup functor $\Theta$ **elementwise** if there are a word $w(x)$ in one variable and a predicate
$\pi(x)$ defined by an equation in $x$ alone (for example $x^{2^k}=1$) such that
$\Theta(X)=\langle w(x):x\in X,\ \pi(x)\rangle$ for every group $X$. Examples: $\mho_k$ ($w=x^{2^k}$, $\pi$ true) and
$T_k$ ($w=x$, $\pi:x^{2^k}=1$). Such $\Theta$ is isomorphism-invariant and **monotone**:
$X\le Y\Rightarrow\Theta(X)\le\Theta(Y)$. Moreover, since $P=G_1\cup G_2\cup G_3$,
$$\Theta(P)=\langle\Theta(G_1),\Theta(G_2),\Theta(G_3)\rangle.\tag{U}$$
(Each generator $w(x)$ of $\Theta(P)$ has $x$ in some $G_v$, and $\pi(x)$ does not depend on the ambient group.)

**Lemma 1 (union squeeze).** Let $P$ be a witness and $\Theta$ elementwise. If $|\Theta(N)|=|\Theta(G_v)|$ for one
$v$, then $\Theta(M)=\Theta(N)=\Theta(G_1)=\Theta(G_2)=\Theta(G_3)=\Theta(P)=:J$, and $J\trianglelefteq P$.

*Proof.* The $G_v$ are isomorphic, so $|\Theta(G_v)|$ does not depend on $v$. By monotonicity
$\Theta(N)\le\Theta(G_v)$, so equal orders give $\Theta(G_v)=\Theta(N)$ for every $v$. By (U),
$\Theta(P)=\Theta(N)$. By monotonicity $\Theta(M)\le\Theta(P)$, and $|\Theta(M)|=|\Theta(N)|=|\Theta(P)|$ since
$M\cong N$. Hence $\Theta(M)=\Theta(P)$. $J=\Theta(P)$ is characteristic in $P$. $\square$

**Corollary 2 (generator ranks; every witness).** $|\mho_1(N)|<|\mho_1(G_v)|$. Equivalently $d(G_v)\le d(N)$, and
consequently $d(P)\le d(N)+1$.

*Proof.* If $|\mho_1(N)|=|\mho_1(G_v)|$, Lemma 1 gives $\mho_1(P)=\mho_1(M)\le M$, so $P/M$ has exponent 2. This
contradicts $P/M\cong C_4$. Hence $|\Phi(N)|<|\Phi(G_v)|$, i.e. $|N|2^{-d(N)}<2|N|2^{-d(G_v)}$, i.e.
$d(G_v)<d(N)+1$. Finally $\Phi(N)\le\Phi(G_v)\le\Phi(P)$ by monotonicity, so
$|N|2^{-d(N)}<|\Phi(P)|=4|N|2^{-d(P)}$, giving $d(P)<d(N)+2$. $\square$

(With $d(P)\ge3$ from round 1, this gives $d(N)=d(M)\ge2$, which is trivial, and $d(P)\in\{d(N),d(N)+1\}$.)

**Corollary 3 (minimal witnesses).** Let $P$ be a witness of least order. Then for every elementwise $\Theta$ with
$\Theta(P)\ne1$ we have $|\Theta(N)|<|\Theta(G_v)|$. In particular:
(a) $|\mho_k(N)|<|\mho_k(G_v)|$ for $1\le k<\log_2\exp P$;
(b) $|T_k(N)|<|T_k(G_v)|$ for every $k\ge1$.

*Proof.* Otherwise Lemma 1 gives a common $J=\Theta(P)\ne1$, and Lemma 10 (with $\Theta=\Psi$) makes $P/J$ a smaller
witness. For (b), $T_k(P)\ne1$ since $P\ne1$. $\square$

*Remark.* $X\mapsto X'$ and $\gamma_c$ are monotone but not elementwise ((U) fails). Theorem B ($|N'|<|P'|$) is a
genuinely stronger statement of the same shape. Lemma 1 also holds for the squeeze between $N$ and $P$ for any monotone
iso-invariant $\Theta$, as in the proof of Proposition E. That is, $|\Theta(N)|=|\Theta(P)|$ forces a common
$J=\Theta(P)$, and then $P/J$ is a witness. For $\Theta=\gamma_c$ this gives: *if $|\gamma_c(N)|=|\gamma_c(P)|$ then
$P/\gamma_c(P)$ is a witness of class $<c$*.

## 2. Power maps in the central elementary regime

Throughout §§2–3, $P$ is a witness in CE: $R=M'N'\le Z(P)$, $\exp R\le2$. Fix $t$ as in Lemma 1 of r3 ($t\in C(1,0)$
after possibly replacing $t$ by $t^{-1}$, $t^4=1$). Put $c_w=[u_w,t]$ for $w\in V$ ($c_0=1$).

**Lemma 4 (basic CE identities).**
(a) $d^2\in Z(P)$ for every $d\in D$.
(b) $t^2$ commutes with $D$ and with $t$; $[m,t^2]=\beta_t(w)$ for every $m\in C(0,w)$.
(c) $M$ and $N$ have class $\le2$, and $\varphi:M\to M$, $\varphi(m)=m^4$, is a homomorphism with values in $Z(P)$.
(d) For $m\in C(0,w)$: $[m,t]^2=c_w^2\in Z(P)$ and $c_w^4=1$.

*Proof.* (a) For $g\in P$, $[d,g]\in[D,P]\le R\le Z(P)$, so $[d^2,g]=[d,g]^d[d,g]=[d,g]^2=1$.
(b) $[t,d]\in N'\le R$, so $[t^2,d]=[t,d]^t[t,d]=[t,d]^2=1$. Write $m=u_wd$ with $d\in D$. Then
$[m,t^2]=[u_w,t^2]^d[d,t^2]=[u_w,t^2]$, since $[u_w,t^2]\in K'\le R$ is central. Also
$[u_w,t^2]=[t^2,u_w]^{-1}=\beta_t(w)$ because $\exp R\le2$.
(c) $M'\le R\le Z(P)$, so $M$ has class $\le2$, and likewise $N$. By the class-2 power formula,
$(ab)^4=a^4b^4[b,a]^6=a^4b^4$ since $\exp M'\le2$. For $m\in M$, $m^2\in D$ (as $M/D\cong C_2^2$), so by (a)
$m^4=(m^2)^2\in Z(P)$.
(d) $[u_wd,t]=[u_w,t]^d[d,t]=c_w[c_w,d][d,t]$ with $[c_w,d]\in[D,D]\le R$ and $[d,t]\in R$ (both central, of
order $\le2$). Here $c_w\in[M,N]\le D$, so its square is central by (a), and $[m,t]^2=c_w^2$. Finally
$u_w^t=u_wc_w$, so by (c) $u_w^4=(u_w^4)^t=(u_w^t)^4=u_w^4c_w^4$, using centrality of $u_w^4$. Hence $c_w^4=1$. $\square$

**Lemma 5 (power maps on all cosets).** Let $m\in C(0,w)$.
1. $(t^2m)^2=m^2\beta_t(w)$ and $(t^2m)^4=m^4$.
2. $(tm)^4=(t^{-1}m)^4=m^4c_w^2$.

Consequently: (i) $I(C(2,0))=I(D)$; (ii) $\sum_{v\ne0}I(C(0,v))=I(D)$; (iii)
$I(C(2,v))=\#\{m\in C(0,v):m^2=\beta_t(v)\}$; (iv) $\varphi(M)=\varphi(D)$, i.e. $\mho_2(M)=\mho_2(D)$;
(v) with $k_D=c_2(D)$: $c_2(G_v)=c_2(N)+2k_D+2k_D\,[c_v^2\in\varphi(D)]$, and $c_2(N)=4k_D$.

*Proof.* 1. $(t^2m)^2=t^4\,(m^{t^2})\,m=m[m,t^2]m=m^2\beta_t(w)$ by Lemma 4(b), with $\beta_t(w)$ central of order
$\le2$. Squaring again: $(t^2m)^4=m^4\beta_t(w)^2=m^4$.

2. $(tm)^2=t^2\,m^t\,m=t^2m[m,t]m=t^2m^2[m,t]^m$. Put $c=[m,t]\in D$. Then $c^m=c[c,m]$ with
$[c,m]\in[D,M]\le R$. So $(tm)^2=t^2e$ with $e=m^2c\,r$, $r\in R$, and $e\in D$. By Lemma 4(b), $t^2$ commutes with
$e$, so $(tm)^4=t^4e^2=e^2=(m^2c)^2$. Inside $D$ (class $\le2$, $D'\le R$): $(m^2c)^2=m^4c^2[c,m^2]$. Here
$[c,m^2]=[c,m][c,m]^m=[c,m]^2=1$, as $[c,m]\in R$ is central of order $\le2$. Hence $(tm)^4=m^4c^2=m^4c_w^2$ by Lemma 4(d). The same computation with $t^{-1}$ in place of $t$ (it is
also in $N\setminus K$, of order 4, with $t^{-2}=t^2$) gives $(t^{-1}m)^4=m^4[m,t^{-1}]^2$. Now
$[m,t^{-1}]=([m,t]^{-1})^{t^{-1}}$, and squares of elements of $D$ are central (Lemma 4(a)), so
$[m,t^{-1}]^2=[m,t]^{-2}=c_w^{-2}=c_w^2$ by Lemma 4(d).

(i) $C(2,0)=t^2D$ and $(t^2d)^2=d^2$ by 1 with $w=0$ ($\beta_t(0)=1$).
(ii) Odd cosets have no involutions (Lemma A), so $I(N)=I(D)+I(C(2,0))=2I(D)$, while
$I(M)=I(D)+\sum_{v\ne0}I(C(0,v))$. Use $I(M)=I(N)$.
(iii) is 1.
(iv)–(v) Every $x\in N$ is $t^{s}d$ with $d\in D$, $s\in\{0,\pm1,2\}$, and by 1–2 (with $w=0$, $c_0^2=[d,t]^2=1$)
$x^4=d^4$. So $c_2(N)=4k_D$. For $w\in V$, $\varphi$ maps $C(0,w)=u_wD$ onto the coset $\varphi(u_w)\varphi(D)$
of the subgroup $\varphi(D)$, each fibre having $k_D$ elements. Hence $c_2(C(0,w))=k_D$ if
$\varphi(u_w)\in\varphi(D)$ and $0$ otherwise, and $c_2(M)=k_D\cdot\#\{w:\varphi(u_w)\in\varphi(D)\}$. Now
$c_2(M)=c_2(N)=4k_D$ forces $\varphi(u_w)\in\varphi(D)$ for all $w$, i.e. $\varphi(M)=\varphi(D)$. Then, by 1–2,
$c_2(C(2,v))=c_2(C(0,v))=k_D$, and $c_2(C(\pm1,v))=\#\{m\in C(0,v):m^4=c_v^2\}$. This equals $k_D$ if
$c_v^2\in\varphi(D)$ and $0$ otherwise ($c_v^2=c_v^{-2}$). Summing over the eight cosets of $G_v$ gives (v). $\square$

**Proposition 6 ($\mho_2$ in CE).**
$$\mho_2(M)=\mho_2(N)=\varphi(D),\qquad \mho_2(G_v)=\varphi(D)\langle c_v^2\rangle,\qquad
\mho_2(P)=\varphi(D)\langle c_w^2:w\in V\rangle .$$
Moreover, **either $c_v^2\in\varphi(D)$ for all $v\ne0$, or $c_v^2\notin\varphi(D)$ for all $v\ne0$.**

*Proof.* By Lemma 5, the fourth powers of elements of $N$ are exactly the $d^4$ ($d\in D$). Those of $M$ form
$\varphi(M)=\varphi(D)$, a subgroup since $\varphi$ is a homomorphism. Those of elements of $G_v$ are
$\varphi(m)$ and $\varphi(m)c_v^2$ with $m\in M$ (cosets $C(\pm1,v)$), and the elements $\varphi(m)$ range over
$\varphi(D)$. All of these are central. The same holds for $P$. The dichotomy follows from Lemma 5(v), since
$c_2(G_v)$ does not depend on $v$. $\square$

## 3. Reduction of the CE regime

**Theorem 7.** Let $P$ be a CE witness of least order among CE witnesses. Then exactly one of the following holds.

- **(α)** $\exp P=4$, $\exp M=\exp N=4$, $c_v^2=1$ for all $v$, and $\beta_t(v)=[c_v,t]\in[D,t]\le N'$. In
  particular $\beta_t(V)\le N'\cap R$.
- **(β)** $c_v^2\notin\varphi(D)$ for every $v\ne0$. Then $\{x\in G_v:x^4\notin\mho_2(N)\}=C(1,v)\cup C(3,v)$ (the odd
  cosets of $G_v$ outside $N$), and $|\mho_2(G_v):\mho_2(N)|=2$.

*Proof.* Suppose (β) fails. By Proposition 6, $c_v^2\in\varphi(D)$ for all $v$, so
$\mho_2(M)=\mho_2(N)=\mho_2(G_v)=\varphi(D)=:J$ for all $v$. Lemma 10 with $\Theta=\Psi=\mho_2$ shows $P/J$ is a
witness. It is CE because $(M/J)'(N/J)'=RJ/J$ is central of exponent $\le2$. If $J\ne1$ this contradicts
minimality. So $\varphi(D)=1$, hence $\varphi(M)=1$ ($\exp M\le4$), $c_v^2=1$, and every fourth power in $P$ is
trivial by Lemma 5 (the elements of $P$ are $t^sm$ and $t^{\pm1}m$, $m\in M$). As $t$ has order 4, $\exp P=4$, and
$\exp N=4$; $M\cong N$ gives $\exp M=4$. Corollary G gives $\beta_t(v)=c_v^2[c_v,t]=[c_v,t]$, with $c_v\in D\le N$.

In (β), by Lemma 5 the fourth power of $x\in G_v$ lies in $\varphi(D)=\mho_2(N)$ if $x\in N$ (where $c_0^2=1$)
or $x\in C(0,v)\cup C(2,v)$. If $x\in C(\pm1,v)$, it lies in the coset $\varphi(D)c_v^2\ne\varphi(D)$. $\square$

*Remarks.* (1) In type (β), $\varphi(D)c_v^2\cap\varphi(D)=\varnothing$ shows $c_2(C(\pm1,v))=0$. So
$c_2(G_v)=6k_D$ and $c_2(P)=10k_D$, consistent with the counting identity $3\cdot6=10+2\cdot4$.
(2) Type (β) would be killed by any isomorphism-invariant way of recovering $\varphi(D)$ inside $G_v$: then Lemma 10
applies with $\Theta=\mho_2$ on $M,N$. The natural candidate $\mho_2(\Phi(G_v))$ fails, since $\Phi(G_v)$ contains
the squares of elements of $C(1,v)$, whose squares in turn are $\varphi(m)c_v^2$.
(3) Type (α) is a genuinely small regime: $\exp P=4$, class 3, $R$ central elementary,
$P'/R\cong C_2^2$, $|P'|=4|R|\ge16$. The nonzero homomorphism $\beta_t$ takes values in $N'$.

## 4. Computer checks (GAP 4.16.1)

These are sanity checks only; every claim above has a hand proof. `check_ce.g` and `check_ce2.g` enumerate Case-2
configurations $(P,M,N)$ (actual quotient maps, no isomorphism hypothesis) with $M'N'$ central of exponent $\le2$
and some $t\in N\setminus K$ with $t^4=1$. For each configuration they test, on **all** elements, Lemma 4(a),
Lemma 5.1–2, $c_v^4=1$, Lemma 5(i), $c_2(N)=4k_D$, the equivalence "$\varphi(M)=\varphi(D)\iff c_2(M)=c_2(N)$", the
$c_2(G_v)$ formula for each $v$, and $\mho_2(N)=\varphi(D)$. They also test $\mho_2(G_v)$, and the dichotomy of
Proposition 6 whenever $c_2(M)=c_2(N)$ and the $c_2(G_v)$ agree.

**Correction found by the checks (and why the proof is unaffected).** In the first script, the formula
$\mho_2(G_v)=\varphi(D)\langle c_v^2\rangle$ was tested *unconditionally*. It failed in exactly the 128 order-64
configurations (in $\mathrm{SG}(64,83)$–$(64,86)$) and in configurations of $\mathrm{SG}(128,456)$–$(128,458)$,
where $c_2(M)\ne c_2(N)$. There $\varphi(u_v)\notin\varphi(D)$, and the general formula is
$\mho_2(G_v)=\varphi(D)\langle\varphi(u_v),c_v^2\rangle$. Proposition 6 uses $\varphi(M)=\varphi(D)$, which Lemma 5(iv)
derives from $M\cong N$. `check_ce2.g` tests the general formula unconditionally and the specialised one only
under $c_2(M)=c_2(N)$. Results: see §4.1 (to be completed from `check_ce2.out`).

### 4.1 Results

Output of `check_ce2.g` (file `check_ce2.out`). Here "configs" counts CE Case-2 configurations $(P,M,N,D,t)$, and "c2MN" counts those with $c_2(M)=c_2(N)$, which is equivalent to $\varphi(M)=\varphi(D)$ (this equivalence is also checked as `phiM`). Among the c2MN configurations, `[all,none,unequal]` records three classes: all $c_v^2\in\varphi(D)$ with $c_2(G_v)$ constant in $v$; none of them; and $c_2(G_v)$ not constant in $v$, which is the non-witness case where the dichotomy does not apply. "bad" counts FAIL lines across every check: `O2N`, `c2N`, `phiM`, `c2Gv`, `O2Gv_gen`, `O2Gv` (the last only when $c_2(M)=c_2(N)$), and `dichotomy`.

| order $|P|$ | configs | c2MN | [all, none, unequal] | bad |
|---|---|---|---|---|
| 32 | 352 | 352 | [352, 0, 0] | 0 |
| 64 | 6016 | 5888 | [5824, 0, 64] | 0 |
| 128 (partial) | 10216 (cumulative) | 8992 (cumulative) | [8176, 0, 816] (cumulative) | 0 |

The order-128 scan hit its 200 s time limit at SmallGroup id 998, so coverage at order 128 is **incomplete**: ids up to 998 were checked. No check failed anywhere. In particular, the general formula $\mho_2(G_v)=\varphi(D)\langle\varphi(u_v),c_v^2\rangle$ held in every configuration, and the specialised formula $\mho_2(G_v)=\varphi(D)\langle c_v^2\rangle$ held whenever $\varphi(M)=\varphi(D)$. The failures of the first script (128 at order 64 and 1264 more at order 128, before its own time limit) `check_ce.g` all came from configurations with $c_2(M)\ne c_2(N)$, where that specialised formula is not claimed. These checks test only Lemmas 4–5, Proposition 6 and the dichotomy. They are not a search for witnesses.

No configuration with equal $c_2(G_v)$ fell in the "none" class (type (β)), so the computer gives no information about type (β) at these orders.

## 5. What is proved and what remains

**Proved here (new; computer-free, building on rounds 1–3):**
1. Lemma 1 (union squeeze), Corollary 2 ($d(G_v)\le d(N)$, $d(P)\le d(N)+1$ in every witness), and Corollary 3
   (strict growth of $\mho_k$ and $T_k$ from $N$ to $G_v$ in a minimal witness).
2. Lemmas 4–5 and Proposition 6: exact square and fourth-power formulas on all sixteen $D$-cosets in CE, including
   $I(C(2,0))=I(D)$, $\sum_{v\ne0}I(C(0,v))=I(D)$, $\varphi(M)=\varphi(D)$ and the all-or-none dichotomy for
   $c_v^2\in\varphi(D)$.
3. Theorem 7: a minimal CE witness has type (α) ($\exp P=4$, $c_v^2=1$, $\beta_t=[c_\cdot,t]$ with values in $N'$)
   or type (β) ($c_v^2\notin\mho_2(D)$ for all $v\ne0$).

**Not proved:** the nonexistence of witnesses in (iii) or (iv), or in CE of class 3. No witness was found either.

**What would close more.**
- *Type (β):* an isomorphism invariant of $G_v$ that recovers $\mho_2(N)=\varphi(D)$ (for example as $\mho_2$ of a
  characteristic subgroup of $G_v$ containing $D$ but avoiding $C(\pm1,v)$). Lemma 10 then applies at once.
- *Type (α):* $\exp P=4$ and class 3. Here every $m\in M$ has $m^2\in D$ with $m^4=1$, and $q(m)=m^2$ restricted to
  $Q=\{m\in M:m^2\in R\}$ is an $R$-valued quadratic map on the $\mathbb F_2$-space $Q/R$, with polar form $[\cdot,\cdot]$.
  Lemma 5(i)–(iii) turns the involution-count conditions into Gauss-sum identities for the forms $\chi\circ q$
  ($\chi\in\widehat R$) on the four cosets. This is the natural analogue of Proposition E's divisibility argument
  ($3\mid I(D)$) and may force $\beta_t(v)=1$ on a line. I did not complete it.
- *(iii)/(iv) outside CE:* Lemma 1 applies to any elementwise functor. The missing ingredient is a computation of some
  $\mho_k$ or $T_k$ on $N$ versus $G_v$ that shows equal orders, as Proposition 6 does in CE.

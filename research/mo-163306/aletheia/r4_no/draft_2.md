# MO 163306 — Round 4, NO track, draft 2

**Status: partial disproof (no_proof for the full question).** The question is **not** settled here. New rigorous
results in this round:

1. **Union-squeeze principle** (Lemma 1, Corollaries 2–3). Unchanged from draft 1, except that the unproved clause
   "$d(P)\in\{d(N),d(N)+1\}$" is deleted (review issue 1).
2. **Theorem 8 (class-two elementary kernels).** Suppose $M\cong N$ have class $\le2$ and elementary abelian derived
   subgroups. Then a witness must satisfy $N'\le Z(P)$, $M'\not\le Z(P)$, $D'\ne1$, $M'\cap N'\ne1$, and the
   distinguished commutators $b_v$ form an injective homomorphism $V\to N'$. Consequences:
   - **Corollary 9:** the whole **central elementary regime** (CE: $M'N'\le Z(P)$, $\exp M'N'\le2$) is impossible.
     This closes the class-3 case "M′N′ central of exponent 2" left open in round 3. It also subsumes Theorem F of
     round 3 and supersedes the type (α)/(β) reduction of draft 1.
   - **Corollary 10:** if $M'\cong C_2^2$, then $M$ has class $\ge3$. So sub-case (iii) survives only with
     $M'\cong C_4$, or with kernels of class $\ge3$.
   - **Proposition 11:** if moreover $|M'\cap N'|=2$, then every $U_v=M'\cap N'$, $b(V)\cap M'\cap N'=1$ and
     $\gamma_3(G_v)\cong C_2^2$.

The argument of Theorem 8 was found by the round-4 verifier (`review_1.md`, "New partial theorem"). Here it is
re-proved line by line, with every step justified, and reorganised so that the order-four case follows from the
general Proposition 11. Sub-cases (iii) and (iv) remain open in general (§6).

**Changes from draft 1, by review issue.**
- Issue 1 (valid): the clause $d(P)\in\{d(N),d(N)+1\}$ is deleted. Only the upper bound $d(P)\le d(N)+1$ is claimed.
- Issue 2 (valid): draft 1's Remark (2) and the §5 suggestion "recover $\varphi(D)$ inside $G_v$" were wrong as a route
  to killing type (β). Recovering $\varphi(D)$ is immediate (from fibre sizes, §3), but descent then only gives
  $\varphi(D)=1$, not a contradiction. Draft 1's remark also confused $\mho_2(\Phi(G_v))$ with $\mho_1(\Phi(G_v))$.
  Type (β) is in fact impossible for a different reason, without minimality (Step 2 of Theorem 8: $c_v^2=1$). All of
  CE is excluded by Corollary 9.
- Issues 3–4 (valid): the reporting of the GAP checks is corrected in §5.
- Remark after Corollary 3: "$\gamma_c$ is not elementwise" is now restricted to $c\ge2$.

## 0. Notation and imported results

$D=M\cap N$, $K=M\Phi(P)$, $P/D\cong\mathbb Z/4\times V$ with $V=\mathbb F_2^2$. $C(s,w)$ is the $D$-coset over
$(s,w)$. So $M=\bigcup_wC(0,w)$, $N=\bigcup_sC(s,0)$, $K=\bigcup_w(C(0,w)\cup C(2,w))$, and
$G_v=\bigcup_{s,\,w\in\{0,v\}}C(s,w)$ for $v\in V\setminus0$. $u_w\in C(0,w)$ are lifts. $I(X)$ and $c_k(X)$ count the
solutions of $x^2=1$ and $x^{2^k}=1$ in a subset $X$. $\mho_k(X)=\langle x^{2^k}\rangle$,
$T_k(X)=\langle x\in X:x^{2^k}=1\rangle$, $T=T_1$, $B(X)=\Omega_1(Z(X))=\{x\in Z(X):x^2=1\}$. We write
$[a,b]=a^{-1}b^{-1}ab$ and $a^b=b^{-1}ab$. Then $[ab,c]=[a,c]^b[b,c]$, $[a,bc]=[a,c][a,b]^c$, $(a^b)=a[a,b]$. A
*witness* is a Case-2 configuration with $M\cong N$ and $G_1\cong G_2\cong G_3$ (Case 1 is impossible by Theorem 4 of
round 1).

Imported results (proved and verified in earlier rounds):
- **Lemma A** (r1): odd cosets $C(\pm1,w)$ contain no involutions.
- **Lemma 9** (r1): $R:=M'N'\le D$, $[D,P]\le R$, $K'\le R$.
- **Lemma 7 and Proposition 8** (r1_no/draft_2.md §§4–5): let $2^m$ be the least order of an element of $P\setminus N$.
  - Lemma 7(b): elements of $P\setminus K$ have order $\ge2^{m+1}$.
  - Lemma 7(c): elements of order $2^m$ occur in every $G_v\setminus N$, and they lie in $C(0,v)\cup C(2,v)$.
  - Proposition 8: $E=\{x\in P:x^{2^m}=1\}$ is not a subgroup.
- **Lemma 10 (Descent, r2):** if $J=\Theta(M)=\Theta(N)=\Psi(G_v)$ for all $v$, with $\Theta,\Psi$
  isomorphism-invariant subgroup functors, then $P/J$ is again a witness.
- **Theorem 11** (r2): $|M'|=|N'|\ge4$. **Theorem B** (r1): $|N'|<|P'|$.

## 1. The union-squeeze principle

A subgroup functor $\Theta$ is **elementwise** if $\Theta(X)=\langle w(x):x\in X,\ \pi(x)\rangle$ for a one-variable
word $w$ and a one-variable equation $\pi$. Examples: $\mho_k$ and $T_k$. Such a $\Theta$ is isomorphism-invariant
and monotone: whether $\pi(x)$ holds does not depend on the ambient group. Since $P=G_1\cup G_2\cup G_3$,
$$\Theta(P)=\langle\Theta(G_1),\Theta(G_2),\Theta(G_3)\rangle.\tag{U}$$

**Lemma 1 (union squeeze).** If $P$ is a witness, $\Theta$ is elementwise and $|\Theta(N)|=|\Theta(G_v)|$ for some $v$,
then $\Theta(M)=\Theta(N)=\Theta(G_v)=\Theta(P)$ for all $v$.

*Proof.* $|\Theta(G_v)|$ does not depend on $v$ because the $G_v$ are isomorphic. Monotonicity gives
$\Theta(N)\le\Theta(G_v)$, so $\Theta(G_v)=\Theta(N)$ for all $v$. By (U), $\Theta(P)=\Theta(N)$. Also
$\Theta(M)\le\Theta(P)$, with $|\Theta(M)|=|\Theta(N)|$ because $M\cong N$. $\square$

**Corollary 2.** In every witness $|\mho_1(N)|<|\mho_1(G_v)|$. Equivalently $d(G_v)\le d(N)$. Also $d(P)\le d(N)+1$.

*Proof.* Otherwise Lemma 1 gives $\mho_1(P)=\mho_1(M)\le M$, so $P/M$ would have exponent 2. This is false because
$P/M\cong C_4$. Since $\Phi=\mho_1$ in 2-groups (Huppert, *Endliche Gruppen I*, III.3.14), $|\Phi(X)|=|X|2^{-d(X)}$.
The strict inequality reads $|N|2^{-d(N)}<2|N|2^{-d(G_v)}$, that is $d(G_v)\le d(N)$. Also
$\Phi(N)\le\Phi(G_v)\le\Phi(P)$ with $\Phi(N)\ne\Phi(G_v)$, so $|N|2^{-d(N)}<4|N|2^{-d(P)}$, that is
$d(P)\le d(N)+1$. $\square$

(No lower bound on $d(P)$ in terms of $d(N)$ is claimed. Draft 1's "$d(P)\in\{d(N),d(N)+1\}$" was unproved.)

**Corollary 3.** In a witness of least order, $|\Theta(N)|<|\Theta(G_v)|$ for every elementwise $\Theta$ with
$\Theta(P)\ne1$. In particular this holds for $\mho_k$ ($1\le k<\log_2\exp P$) and for $T_k$ ($k\ge1$).

*Proof.* Otherwise Lemma 1 and Lemma 10 make $P/\Theta(P)$ a smaller witness. $\square$

*Remark.* For $c\ge2$, $\gamma_c$ is monotone and isomorphism-invariant but not elementwise. Still, the squeeze
between $N$ and $P$ works for any monotone isomorphism-invariant $\Theta$. Indeed, $|\Theta(N)|=|\Theta(P)|$ forces
$\Theta(N)=\Theta(G_v)=\Theta(P)$, and also $\Theta(M)=\Theta(P)$, so $P/\Theta(P)$ is a witness.

## 2. Power maps in CE (draft 1 §2; verified in review_1, now subsumed)

For the record, the following statements of draft 1 were verified by the round-4 verifier. Proofs are in
`draft_1.md` §2.

Assume CE and fix $t\in C(1,0)$ with $t^4=1$ (r3, Lemma 1), with $c_w=[u_w,t]$ and $\beta_t(w)=[t^2,u_w]$. Then:
- **Lemma 4.** $d^2\in Z(P)$ for $d\in D$. $t^2$ centralizes $D$. $m\mapsto m^4$ is a central-valued homomorphism
  on $M$. $c_w^4=1$.
- **Lemma 5.** For $m\in C(0,w)$: $(t^2m)^2=m^2\beta_t(w)$, $(t^{\pm1}m)^4=m^4c_w^2$. Moreover
  $\varphi(M)=\varphi(D)$ and $c_2(G_v)=6k_D+2k_D[c_v^2\in\varphi(D)]$.
- **Proposition 6.** $\mho_2(M)=\mho_2(N)=\varphi(D)$ and $\mho_2(G_v)=\varphi(D)\langle c_v^2\rangle$. Also, either
  $c_v^2\in\varphi(D)$ for all $v\ne0$, or for none.

**Correction to draft 1, Remark (2) and §5 (review issue 2).** In $G_v$, the fibres of $x\mapsto x^4$ over the
elements of $\varphi(D)$ have $6k_D$ elements each in branch (β) and $8k_D$ in the other branch. Over the elements of
$\varphi(D)c_v^2$ they have $2k_D$ elements in branch (β), and all other fibres are empty. So $\varphi(D)$ is recovered
isomorphism-invariantly as the subgroup generated by the values with maximal fibre. Descent then gives only
$\varphi(D)=1$ in a minimal witness, in **both** branches. It is not a contradiction. Draft 1's Theorem 7 remains
true as stated, but it is now vacuous: by Corollary 9, CE has no witness at all.

## 3. Theorem 8: kernels of class ≤ 2 with elementary abelian derived subgroups

**Standing hypotheses for §3.** $P$ is a witness, and $M$ (hence $N$) has class $\le2$ with $M'$ elementary abelian.
Put
$$H=M',\quad F=N',\quad J=H\cap F,\quad R=HF .$$

**Step 0 (basic facts).**
(a) $H,F\trianglelefteq P$, $R\le Z(D)$, $R$ is elementary abelian, $J\le Z(P)$, and $[R,P]\le J$.
(b) For $a\in Z(D)$ the map $a\mapsto[a,u]$ ($u\in M$) is a homomorphism into $H$. It does not depend on the choice of
$u$ within its $D$-coset, and it is multiplicative in $u$.

*Proof.* (a) $H,F$ are characteristic in the normal subgroups $M,N$. Since $M/D$ and $N/D$ are abelian, $H,F\le D$.
Class $\le2$ gives $H\le Z(M)$ and $F\le Z(N)$. Hence $H$ and $F$ centralize $D$ and each other, so $R=HF\le Z(D)$, and
$R$ is elementary abelian. Next, $J\le Z(M)\cap Z(N)=Z(P)$ since $P=MN$ (Case 2). Also $[H,N]\le H\cap N'=J$ (using
$H\le D\le N$ and $H\trianglelefteq P$), $[H,M]=1$, $[F,M]\le F\cap M'=J$ and $[F,N]=1$, so $[R,P]\le J$.
(b) $[a,u]\in M'=H\le Z(M)$, so $[ab,u]=[a,u]^b[b,u]=[a,u][b,u]$. Next, $[a,ud]=[a,d][a,u]^d=[a,u]$ for $d\in D$,
because $a\in Z(D)$. Finally $[a,uu']=[a,u'][a,u]^{u'}=[a,u'][a,u]$. $\square$

**Step 1 (an axis of order four).**
(a) $m=1$: every $G_v\setminus N$ contains an involution, and it lies in $C(0,v)\cup C(2,v)$.
(b) $S=\{x\in K:x^4=1\}$ is a subgroup with $SD=K$.
(c) There is $t\in N\setminus K$ with $t^4=1$. Then $s:=t^2\in C(2,0)$ is an involution centralizing $D$, and
$s\in Z(N)$.

*Proof.* (a) First we show that $x\mapsto x^4$ is an endomorphism of $K$ with abelian image. $K'\le R$ (Lemma 9) is
elementary abelian, and $[K',K]\le[R,P]\le J\le Z(P)$. For $a,b\in K$: $[a,b]^a=[a,b][[a,b],a]$ with
$[[a,b],a]\in J$. Hence $[a^2,b]=[a,b]^a[a,b]=[a,b]^2j=j\in J$. Then $[a^2,b^2]=[a^2,b][a^2,b]^b=j^2=1$. For $r\in K'$,
$[a,r]\in J$ is central of order $\le2$, so $[a^2,r]=[a,r]^a[a,r]=1$. Now $(ab)^2=a^2b^2c$ with $c=[b,a]^b\in K'$, and
$a^2,b^2,c$ commute pairwise. So $(ab)^4=a^4b^4c^2=a^4b^4$. All fourth powers commute (because $[a^2,b^2]=1$), so
$\varphi_K:x\mapsto x^4$ is a homomorphism with abelian image. For $k\ge2$,
$\{x\in K:x^{2^k}=1\}=\varphi_K^{-1}(\Omega_{k-2}(\varphi_K(K)))$ is a subgroup.

If $m\ge2$, Lemma 7(b) gives $E\subseteq K$, so $E=\{x\in K:x^{2^m}=1\}$ is a subgroup. This contradicts
Proposition 8. Hence $m=1$, and Lemma 7(c) gives the involutions and their location.

(b) $S$ is a subgroup by (a). It contains an element over $(0,v)$ or $(2,v)$ for each $v\ne0$. If $C(2,0)$ contains
an involution, then $SD/D$ contains $(2,0)$ and maps onto $V$, so $SD/D=K/D$. Otherwise $I(N)=I(D)$ by Lemma A, while
$I(M)=I(D)+\sum_{v\ne0}I(C(0,v))$. Then $I(M)=I(N)$ forces $I(C(0,v))=0$, so the involution of each $G_v\setminus N$
lies in $C(2,v)$. The sum of $(2,v)$ over the three $v\ne0$ is $(6,0)=(2,0)\in SD/D$, so again $SD=K$.

(c) By (b), each of the eight $D$-cosets of $K$ meets $S$ in a coset of $S\cap D$. Hence $c_2(M)=4|S\cap D|$, and
$c_2(D\cup C(2,0))=2|S\cap D|$. Since $c_2(N)=c_2(M)$, some $t\in C(1,0)\cup C(3,0)$ has $t^4=1$. Then
$s=t^2\in C(2,0)$ (because $x\in C(s',w)$ implies $x^2\in C(2s',0)$), so $s\ne1$ and $s^2=1$. For $d\in D$,
$[t,d]\in F\le Z(N)$ has order $\le2$, so $[s,d]=[t,d]^t[t,d]=[t,d]^2=1$. Since $N=\langle D,t\rangle$, $s\in Z(N)$.
$\square$

**Step 2 (the involution $z$, and nonzero $b_v$).** Fix $t,s$ as in Step 1.
(a) $T(N)=T(D)\times\langle s\rangle$. There is an involution $z\in B(T(M))\setminus D$, and $T(M)=T(D)\times\langle
z\rangle$. Let $y\in V$ be the direction of $z$, so $z\in C(0,y)$. Then $C(0,v)$ contains no involution for
$v\notin\{0,y\}$.
(b) Choose lifts with $u_y=z$. Put $c_v=[u_v,t]\in D$ and $b_v=[s,u_v]$. Then $b_v\in R$, and $b_v$ does not depend on
the lift. Every $G_v'$ is elementary abelian, $c_v^2=1$ for every lift, and $b_v=[c_v,t]\in F$.
(c) $b_v\ne1$ for all $v\ne0$, and $b_{v_1},b_{v_2},b_{v_3}$ are pairwise distinct.

*Proof.* (a) Involutions of $N$ lie in the even part $D\cup sD$ (Lemma A). $(sd)^2=d^2$ because $s$ centralizes $D$.
So the involutions of $N$ are the involutions $d$ of $D$, $s$, and the $sd$ with $d$ an involution of $D$. These
generate $T(D)\times\langle s\rangle$ ($s\notin D$, $s$ central in $N$). So $Z(T(N))=Z(T(D))\times\langle s\rangle$ and
$|B(T(N))|=2|B(T(D))|$. Since $M\cong N$ gives $T(M)\cong T(N)$, $|B(T(M))|=2|B(T(D))|$. If $B(T(M))\le D$, every
element of $B(T(M))$ would be an involution (or 1) of $D$, hence in $T(D)$, central in $T(M)\supseteq T(D)$, hence in
$B(T(D))$. This is impossible by orders. So there is $z\in B(T(M))\setminus D$. Then $z\notin T(D)$ and $z$ centralizes
$T(D)$, so $T(D)\times\langle z\rangle\le T(M)$. Both have order $2|T(D)|$ (as $|T(M)|=|T(N)|$), so they are equal.
All involutions of $M$ lie in $T(M)\subseteq D\cup zD$.

(b) $c_v\in[M,N]\le M\cap N=D$. $b_v\in[K,K]\le R$ by Lemma 9. Also $[s,u_vd]=[s,d][s,u_v]^d=[s,u_v]$, because $s$
centralizes $D$ and $R\le Z(D)$.

In $P/R$, $D/R$ is central (as $[D,P]\le R$). $G_v/R$ is generated by $D/R$, $tR$ and $u_vR$. Hence $G_v'R/R$ is the
normal closure of $[u_v,t]R$, which is central, so $G_v'R/R=\langle c_vR\rangle$. For $v=y$: $z^t$ is an involution of
$M$, so $z^t\in T(M)$, and it commutes with $z\in Z(T(M))$. Then $c_y=z^{-1}z^t=zz^t$ has $c_y^2=1$. Therefore
$G_y'\le R\langle c_y\rangle$, which is elementary abelian because $c_y\in D$ centralizes $R\le Z(D)$. Being
elementary abelian is isomorphism-invariant, so every $G_v'$ is elementary abelian. Since every $[u_v,t]$ (for any
lift) lies in $G_v'$, we get $c_v^2=1$ for every lift.

Finally, $u_v^t=u_vc_v$, so $u_v^{t^2}=(u_vc_v)^t=u_vc_vc_v^t=u_vc_v^2[c_v,t]=u_v[c_v,t]$. Hence
$[u_v,s]=[c_v,t]\in[D,N]\le F$, and $b_v=[u_v,s]^{-1}=[c_v,t]$ because $\exp F\le2$.

(c) If $b_v=1$, then $s$ commutes with every element of $C(0,v)=u_vD$, so $(sm)^2=m^2$ there. The involution of
$G_v\setminus N$ from Step 1(a) then gives an involution in $C(0,v)$, so $v=y$ by (a).

Suppose $b_y=1$. The involutions of $G_y$ lie in $D\cup sD\cup zD\cup szD$ (Lemma A). By (a) and $(sx)^2=x^2$ for
$x\in D\cup zD$, they all lie in $T(D)\langle z,s\rangle=T(D)\times\langle z\rangle\times\langle s\rangle$. This is
a direct product because $s$ commutes with $D$ and $z$, and $z$ centralizes $T(D)$. Conversely, all its generators are
involutions of $G_y$, so $T(G_y)=T(D)\times\langle z\rangle\times\langle s\rangle$, and
$|B(T(G_y))|=4|B(T(D))|$. Now take $v\ne y$, so $b_v\ne1$. No element of $C(0,v)\cup C(2,v)$ commutes with $s$, because
$[s,u_vd]=b_v$ and $[s,su_vd]=b_v$. Since $s\in T(G_v)$ and $T(G_v)$ lies in the even part of $G_v$, every element of
$Z(T(G_v))$ lies in $D\cup sD$. An element $ds^e$ of $B(T(G_v))$ has $d^2=1$ and centralizes $T(D)$, so
$d\in B(T(D))$. Therefore $|B(T(G_v))|\le2|B(T(D))|$, which contradicts $G_v\cong G_y$. So $b_y\ne1$, and hence every
$b_v\ne1$.

If $b_v=b_w$ for $v\ne w$, then $s^{u_v}=s^{u_w}$, so $u_vu_w^{-1}\in C(0,v+w)$ centralizes $s$. This contradicts
$b_{v+w}\ne1$. $\square$

**Step 3 ($F$ is central).** Let $A=B(D)$ and $A_0=C_A(t)$. Then $F\le A_0$, $A_0\le Z(P)$, and $F\le Z(P)$.
Consequently $v\mapsto b_v$ is an injective homomorphism $b:V\to F$.

*Proof.* $F\le Z(N)$ is elementary abelian and lies in $D$, so $F\le A_0$. For $a\in A$, write $\lambda_v(a)=[a,u_v]$.
This is a homomorphism $A\to H$ by Step 0(b), and $L_v:=\lambda_v(A_0)$. Also $\lambda_{v+w}=\lambda_v\lambda_w$ (Step
0(b)), and $\lambda_y=1$ because $z=u_y$ centralizes $T(D)\supseteq A$. Hence $\lambda_v=\lambda_{v+y}$, so the two
directions $v\ne y$ have the same $\lambda$.

*Central involutions of $G_v$.* Let $x\in B(G_v)$. Then $x$ commutes with $s$, so $x\notin C(0,v)\cup C(2,v)$ by Step
2(c). Also $x$ is not in an odd coset (Lemma A). So $x=as^e$ with $a\in D$. Commuting with $D$ and with $t$ forces
$a\in Z(D)$ with $[a,t]=1$, and $x^2=a^2=1$, so $a\in A_0$. Then $[as^e,u_v]=[a,u_v]^{s^e}[s^e,u_v]=\lambda_v(a)b_v^e$,
because $s$ centralizes $H\le D$. Conversely, every such $as^e$ with $\lambda_v(a)b_v^e=1$ lies in $B(G_v)$, since
$G_v=\langle D,t,u_v\rangle$. The map $(a,e)\mapsto\lambda_v(a)b_v^e$ is a homomorphism $A_0\times C_2\to R$, with image
$\langle L_v,b_v\rangle$. Hence
$$|B(G_v)|=\frac{2|A_0|}{|\langle L_v,b_v\rangle|}.$$
For $v=y$, $L_y=1$ and the denominator is 2. Equality of the three orders forces $L_v\le\langle b_v\rangle$ for all $v$.
For the two directions $v\ne y$, $L_v=L_{v+y}\le\langle b_v\rangle\cap\langle b_{v+y}\rangle=1$, because these are
distinct groups of order 2 (Step 2(c)). So $A_0$ centralizes every $u_v$, and $D$, and $t$. Hence $A_0\le Z(P)$, and
in particular $F\le Z(P)$.

Finally $b_{v+w}=[s,u_vu_w]=[s,u_w][s,u_v]^{u_w}=b_wb_v$, because $u_vu_w$ is a lift over $v+w$ and $b_v\in F$ is now
central. Injectivity is Step 2(c). $\square$

**Step 4 (third terms, and $U_v\ne1$ somewhere).** Re-choose lifts so that $x_v=s^{e_v}u_v$ is an involution, where
$e_v\in\{0,1\}$ and $u_y=z$, $e_y=0$. This is possible by Step 1(a). It does not change $b_v$, and $c_v^2=1$ still holds.
Then:
(a) $c_v$ commutes with $u_v$.
(b) For $d\in D$, $[c_v,d]=[[d,u_v],t]\in J$. Put $U_v=[c_v,D]$, a subgroup of $J$. The map
$\mu:v\mapsto(d\mapsto[[d,u_v],t])$ is a homomorphism $V\to\operatorname{Hom}(D,J)$ that does not depend on the lifts.
So $U_v=\mu(v)(D)$.
(c) $G_v'=\langle F,[D,u_v],c_v\rangle$ and $\gamma_3(G_v)=\langle U_v,b_v\rangle\le Z(P)$. In particular every $G_v$ has
class exactly 3.
(d) $\mu\ne0$: some $U_v\ne1$. Consequently $D'\ne1$, $J\ne1$ and $H\not\le Z(P)$.

*Proof.* (a) $[x_v,t]=[s^{e_v},t]^{u_v}[u_v,t]=c_v$. From $x_v^2=1$: $1=[x_v^2,t]=[x_v,t]^{x_v}[x_v,t]=c_v^{x_v}c_v$, so
$c_v^{x_v}=c_v^{-1}=c_v$. Since $s$ centralizes $c_v\in D$, $c_v$ also commutes with $u_v=s^{e_v}x_v$.

(b) Let $d\in D$. We have $d^t=d[d,t]$ with $[d,t]\in F\le Z(P)$, and $u_v^t=u_vc_v$. Then
$[d,u_v]^t=[d[d,t],u_vc_v]=[d,u_vc_v]=[d,c_v][d,u_v]^{c_v}=[d,c_v][d,u_v]$, using $H\le Z(M)$. So
$[d,c_v]=[d,u_v]^t[d,u_v]^{-1}=[[d,u_v],t]$, because $H$ is abelian and normal. This lies in $[H,N]\le J$, and
$[c_v,d]=[d,c_v]^{-1}=[d,c_v]$ since $\exp J\le2$. The map $d\mapsto[c_v,d]$ is a homomorphism because its values are
central. For lift-independence and additivity: $u\mapsto[d,u]$ is multiplicative on $M$ (as $H\le Z(M)$), and
$h\mapsto[h,t]$ is a homomorphism on $H$ (its values lie in $J\le Z(P)$). Changing $u_v$ to $u_vd'$ multiplies $[d,u_v]$
by $[d,d']\in D'\le J$, and $J$ is killed by $[\cdot,t]$. Also $u_vu_w$ is a lift over $v+w$.

(c) Put $W=\langle F,[D,u_v],c_v\rangle\le G_v'$ (every generator is a commutator in $G_v$, and $F=N'\le G_v'$). We
check the commutators of the generators of $W$ with the generators $D,t,u_v$ of $G_v$:
- $F$ is central.
- For $h\in[D,u_v]\le H$: $[h,D]=[h,u_v]=1$ (as $H\le Z(M)$), and $[h,t]\in U_v$ by (b) and multiplicativity.
- For $c_v$: $[c_v,D]=U_v\le J\le F$, $[c_v,u_v]=1$ by (a), and $[c_v,t]=b_v\in F$.

All of these lie in $W$, so $W\trianglelefteq G_v$. $G_v/W$ is abelian because $[D,D]\le J$, $[D,t]\le F$, $[D,u_v]$,
$[u_v,t]=c_v$ all lie in $W$. Hence $G_v'=W$. Further, $\gamma_3(G_v)=[W,G_v]$ is the normal closure of the
commutators just listed (for $W=\langle X\rangle\trianglelefteq G=\langle Y\rangle$, $[W,G]$ is the normal closure of
$\{[x,y]\}$; this follows from $[ab,g]=[a,g]^b[b,g]$ and $[a,gh]=[a,h][a,g]^h$, cf. Robinson, *A Course in the Theory
of Groups*, 5.1.5–5.1.7), all of which lie in $U_v\langle b_v\rangle\le J F\le Z(P)$. So
$\gamma_3(G_v)=\langle U_v,b_v\rangle$. It is nontrivial ($b_v\ne1$) and central, so the class is 3.

(d) Suppose $\mu=0$, so all $U_v=1$. Then $c_v\in D$ centralizes $D$ and $c_v^2=1$, so $c_v\in A$. By (c), the
generators $F$ and $[D,u_v]$ of $G_v'$ are central in $G_v$ (their commutators with $t$ lie in $U_v=1$). So
$C_{G_v}(G_v')=C_{G_v}(c_v)$. Now $c_v$ commutes with $D$, $s$ and $u_v$, but not with $t$ ($[c_v,t]=b_v\ne1$). Hence
$$X_v:=C_{G_v}(G_v')=\langle D,s,u_v\rangle=G_v\cap K,$$
a characteristic subgroup of index 2. Therefore $X_1\cong X_2\cong X_3$.

Repeat the count of Step 3 in $X_v$, where commuting with $t$ is not required. A central involution of $X_v$ commutes
with $s$, so it is $as^e$ with $a\in A$, and it is central iff $\lambda_v(a)b_v^e=1$. So
$|B(X_v)|=2|A|/|\langle\lambda_v(A),b_v\rangle|$. Since $\lambda_y=1$, $\lambda_v=\lambda_{v+y}$ and the $b_v$ are
distinct, the same argument gives $\lambda_v(A)=1$ for all $v$. So $A\le Z(M)$, hence $A\le B(M)$. On the other hand,
$a\mapsto[a,t]$ is a homomorphism $A\to F$ (with central values), and it takes the three distinct nonidentity values
$b_v=[c_v,t]$ at $c_v\in A$. So its image has order $\ge4$, and $|A_0|\le|A|/4$. Now $B(N)=A_0\times\langle s\rangle$:
a central involution of $N$ is even (Lemma A), of the form $as^e$, and it is central iff $a\in A_0$; and $s\in Z(N)$.
Hence $|B(N)|=2|A_0|\le|A|/2<|A|\le|B(M)|$, which contradicts $M\cong N$. So $\mu\ne0$.

Then some $U_v\ne1$, so $1\ne U_v\le D'\cap J$. If $H\le Z(P)$, then $[[d,u_v],t]=1$ for all $d$, so $\mu=0$.
$\square$

**Theorem 8.** In a witness whose kernels have class $\le2$ and elementary abelian derived subgroups, all of the
following hold: $N'\le Z(P)$; $M'\not\le Z(P)$ (so $M'\ne N'$); $D'\ne1$; $M'\cap N'\ne1$; $b:V\to N'$ is injective;
every $G_v'$ is elementary abelian; every $G_v$ has class 3; and $|M'|=|N'|\ge8$.

*Proof.* Steps 1–4 give everything except the last claim and $M'\ne N'$. If $M'=N'$, then $M'=F\le Z(P)$,
contradicting $H\not\le Z(P)$. The bound $|M'|\ge8$ is Corollary 12 below. $\square$

**Corollary 9 (CE is impossible).** No witness has $R=M'N'\le Z(P)$ with $\exp R\le2$.

*Proof.* CE implies $M'\le Z(M)$ and $N'\le Z(N)$ with $M',N'$ elementary abelian, so Theorem 8 applies. But
$M'\le R\le Z(P)$ contradicts $M'\not\le Z(P)$. $\square$

This closes the round-3 open case "class 3 with $M'N'$ central of exponent 2" (Corollary G context). It also
contains Theorem F (class 2 with $M'$ elementary abelian), since class 2 gives $P'\le Z(P)$, and then
$R\le P'$ is central and elementary abelian (being generated by the elementary abelian $M'$ and $N'$ inside the
abelian group $Z(P)$).

**Proposition 11 ($|J|=2$).** Under Theorem 8's hypotheses, if $|J|=2$, then $U_v=J$ for every $v$,
$b_v\notin J$ for every $v$, and $\gamma_3(G_v)=J\times\langle b_v\rangle\cong C_2^2$.

*Proof.* $\mu\ne0$ takes values in the $\mathbb F_2$-space $\operatorname{Hom}(D,J)$, and $U_v=J$ iff $\mu(v)\ne0$.
Since $b$ is injective and $|J|=2$, at most one $v$ has $b_v\in J$. By Step 4(c),
$|\gamma_3(G_v)|=|U_v\langle b_v\rangle|$, and this is the same for all $v$.

If $\ker\mu=\{0,v_0\}$, then $\gamma_3(G_{v_0})=\langle b_{v_0}\rangle$ has order 2. For the other two directions
$U_v=J$, so $|J\langle b_v\rangle|=2$ forces $b_v\in J$ for both of them. This is impossible.

So $\mu$ is injective and $U_v=J$ for all $v$. Then $|\gamma_3(G_v)|=2$ if $b_v\in J$, and $4$ otherwise. At most one
$v$ has $b_v\in J$, and the orders agree, so no $v$ does. $\square$

**Corollary 12 (order four is impossible).** Under Theorem 8's hypotheses, $|M'|\ne4$. Hence $|M'|\ge8$.

*Proof.* Let $|H|=|F|=4$. Then $J\ne1$ by Step 4(d). If $J=F$, then $F\le H$, and $|H|=|F|$ gives $H=F\le Z(P)$
(Step 3), contradicting $H\not\le Z(P)$ (Step 4(d)). So $|J|=2$.
The injective homomorphism $b$ maps $V$ onto $F$ (both have order 4), so $b(V)\supseteq J$. This contradicts
Proposition 11. Theorem 11 of round 2 gives $|M'|\ge4$. $\square$

**Corollary 10 (sub-case (iii)).** If $M'$ is a Klein four group, then $M$ has class $\ge3$. Combined with round 3, a
witness with $|M'|=4$ has $M'\ne N'$, $|P'|\ge16$, and either $M'\cong C_4$, or $M'\cong C_2^2$ with $M$ of class
$\ge3$.

## 4. What the proof of Theorem 8 actually uses

The proof uses only isomorphism-invariant counts: $|B(T(\cdot))|$ for $M,N,G_v$; $|B(G_v)|$; $|B(X_v)|$ for the
characteristic subgroup $X_v=C_{G_v}(G_v')$; $|B(M)|=|B(N)|$; whether $G_v'$ is elementary abelian; and
$|\gamma_3(G_v)|$. Note how the round-3 question "an invariant detecting whether $t^2$ is central" is answered. It is
not a single invariant. Comparing $|B(T(G_v))|$ across $v$ shows that $s=t^2$ centralizes no element of $C(0,v)$
(Step 2(c)). Comparing $|B(G_v)|$ then forces $N'$ to be central. Comparing $|B(X_v)|$ and $|B(M)|$ versus $|B(N)|$
finally gives the contradiction.

## 5. Computer checks (GAP 4.16.1; sanity checks only, all claims have hand proofs)

Corrected reporting of draft 1's checks (review issues 3–4):
- `check_ce.g` / `check_ce2.g` choose one axis $t$ (`ts[1]`) per configuration and loop over all $m$ for that $t$.
  "FAIL" counts are counts of failed **line tests**, not of configurations. The 128 failures at order 64 (IDs 83–86)
  come from 64 marked pairs with two failures each. At order 128, failures also occur at IDs 459–461, 473–485 and
  837–842, not only at 456–458. All failures are for the unconditional formula $\mho_2(G_v)=\varphi(D)\langle
  c_v^2\rangle$ in configurations with $c_2(M)\ne c_2(N)$, where it is not claimed.
- In `check_ce2.out` the counters are cumulative over all orders. Order 64 alone contributes 5,664 configurations and
  5,536 with $c_2(M)=c_2(N)$. The order-128 guard fired before ID 998, so IDs 1–997 were completed. No check failed.
  These are not witness searches.

Checks of Theorem 8's intermediate claims (by the verifier, files in this directory): `check_review_1.g`,
`check_review_1_centers.g` and `check_review_1_extension.g`. They cover exhaustive orders 16–32, part of order 64
(guard at ID 260), and selected IDs at orders 128 and 256. They also include an explicit order-256 control
$\mathrm{SG}(256,13945)$ with noncentral $M'$ and $U_v\ne1$. There were no failures, in particular for the formulas
of Steps 2–4: the center formula, the forced-$F$ conclusion, the mixed-commutator formula, $U$-additivity, the third
term $\gamma_3(G_v)=\langle U_v,b_v\rangle$ (459 tests), and the characteristic even subgroup $X_v$ (96 tests).

New check for this draft: `check_draft2_J2.g` / `.out`. Its scope is Case-2 marked configurations whose kernels have
class $\le2$ and elementary abelian derived subgroups (no isomorphism assumed), namely the explicit control, order 64
(all IDs, cap 12 pairs each) and order 128 (IDs up to the time guard before ID 838, cap 6). In all 1,179 configurations
with $F\le Z(P)$ and an axis $t$, it checked the additivity $b_{v_1}b_{v_2}=b_{v_3}$ (Step 3) and lift-independence of
$b_v$. There were no failures. The tests of the $\gamma_3$ formula and of Proposition 11 that require all $b_v\ne1$
were **not exercised**: no configuration at these orders had all three $b_v\ne1$. This is consistent with Theorem 8,
which puts witnesses of this kind at large order. Proposition 11 is a purely formal consequence of Step 4(c) and Step
3.

## 6. What is proved and what remains

**Proved (computer-free, building on rounds 1–3):**
1. Lemma 1, Corollary 2 ($d(G_v)\le d(N)$, $d(P)\le d(N)+1$) and Corollary 3.
2. Theorem 8: kernels of class $\le2$ with elementary abelian $M'$ force $N'\le Z(P)$, $M'\not\le Z(P)$, $D'\ne1$,
   $M'\cap N'\ne1$, injective $b$, every $G_v$ of class 3 with elementary abelian $G_v'$, and $|M'|\ge8$.
3. Corollary 9: CE is impossible. This closes round 3's class-3 CE case.
4. Corollaries 10 and 12 and Proposition 11 (the $|J|=2$ structure).

**Retracted or corrected:** the clause $d(P)\in\{d(N),d(N)+1\}$, and the "recover $\varphi(D)$" route to type (β).
Type (β) is now known to be empty, since $c_v^2=1$ always holds in this regime.

**Still open:**
- (iii) $|M'|=4$ with $M'\ne N'$, $|P'|\ge16$, and either $M'\cong C_4$ or $M$ of class $\ge3$.
- (iv) $|M'|\ge8$, including class-$\le2$ elementary kernels with the structure of Theorem 8 and Proposition 11.
- Kernels with non-elementary derived subgroups, or of class $\ge3$.

**What would close more.**
- *Class-2 elementary kernels with $|M'|\ge8$.* All the data are now linear over $\mathbb F_2$: the injective
  $b:V\to F$, the nonzero $\mu:V\to\operatorname{Hom}(D,J)$, the forms $\lambda_v$ on $A$, and $A_0\le Z(P)$. A next
  step is to compare $|Z(G_v)|$ (not only $|B(G_v)|$), $|G_v'|=|F[D,u_v]\langle c_v\rangle|$, and
  $|C_{G_v}(\gamma_3(G_v))|$ across $v$, together with $|Z(M)|=|Z(N)|$. These look likely to force $\mu$ to vanish on a
  line, against Proposition 11 when $|J|=2$.
- *Exponent-4 derived kernels* ($M'\cong C_4$ etc.). The proof needs $\exp R\le2$ in Step 1 ($[a^2,b]\in J$) and
  Step 2 ($c_y^2=1$). A version with $\Omega_1$ and $\mho_1$ of $R$ and the descent through $\mho_1(R)$ (if it is
  common to $M$, $N$ and the $G_v$) would be the natural generalisation.

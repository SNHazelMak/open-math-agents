# Adversarial review of `leaf_O2_draft.md`

**Verdict: minor, for a split only.** The draft itself states that it is a *partial result, not a proof of `leaf_O2`*, and I agree. `leaf_O2` stays OPEN.

The exclusions in §2, §3a–3d, §4 and §4a check out as sub-branch closures. Two small justification gaps need to be filled (listed below). The §5 remainder is exhaustive. The derived order bound $|P|\ge2^{15}$ is correct once the omitted fact $a\ne2$ is added. As CASETREE already says, a size bound is not a closure.

## Mechanical screen

- I ran `leaf_O2_check.g` in GAP 4.16.1 (about 38 s). All assertions passed and every printed value matches the draft:
  - local $q=2$ model: $(|P|,|T|,|C|)=(2048,128,16)$;
  - local $q=4$ model: $|P|=8192$;
  - nonsplit §4 group: third-term pairs $[[1,2],[1,2],[2,2]]$;
  - §3c index-eight census: $[59,49]$, i.e. 59 groups, 49 of them with one abelian maximal subgroup and none with two;
  - §4a alternating-form check: all 32 scalar choices passed;
  - cyclic Jordan totals: $[1,1,1]$ at order 2, $[3,1,1]$ at order 4, $[2,0,0]$ at order 8, and zero beyond.
- I checked separately the commutator identities the draft uses on every group of order 64, with 20 random tuples per group: $[a,g^2]=[a,g][a,g]^g$, $(xh)^2=x^2h^2[h,x]^h$, $[x^2,h]=[x,h]^x[x,h]$ and $(hx)^2=h^2x^2[x,h]^x$. There were 0 failures.
- These are local action models, not witnesses. Both split models have $|Q|=2$ and $u=2$, and $|M'|=4$, $|N'|=8$. They therefore do not exercise the isomorphism-dependent contradictions. Each of those I checked by hand, as described below.

## Sources

The draft uses only the following inputs:
- c3/test1 H5.5–H5.6 as encoded in CASETREE N10/O2: $b=2$, the index-four equalities and elementary CD bottoms;
- F4 (exterior involutions) and F7–F10;
- $B(X)=\Omega_1Z(X)$ (CASETREE line 73);
- the descent criterion. This is the generalized form "$J\le D$ normal in $P$, $\alpha(J)=J$, given by a common intrinsic rule in the $G_i$", which is CASETREE's descent with the rule required only on the overgroups.

All of these are citable. None of the order-bound or conditional results on the do-not-cite lists is used. No exhaustive witness search is claimed.

## Step-by-step check

**§1. Correct.**
- Checked: $H\cap N=F$, $HN=P$, $HM=K$, $[H\cap M:B]=2$, $Q=P/H\simeq N/F\simeq G_i/B_i$ and formula (1).
- $[H:A]=[T:C]=4q$ follows from CD duality on $D$ and the index-four equalities.

**§2. Correct.**
- $C_{K_M}(x)=C$ and $\dim E=2$ follow from optimality.
- $u\ge2$ holds because $(t-1)U$ is a plane in $R$.
- $L=[C,N]=[K_i,G_i]$ holds via $K_i=C(W\cap K_i)$.
- On the endomorphism $f$:
  - its kernel is $\langle\xi\rangle$;
  - the intertwining gives $c(f(S))=c(S\langle\xi\rangle)-2$. I rederived this from $V_0^S=C^S\oplus W_0$, which holds because $W_0$ is trivial;
  - $c(S)>\log_2|S|$ holds.
- First bullet: if $f(S)=S$ then descent follows, so every nontrivial fully invariant subgroup contains $\xi$.
- $q=2$ forces $Q$ to be elementary, and $\alpha(A)\ne A$, $\alpha(T)\ne T$.
- The cyclic fully invariant exclusion is correct:
  - $F/A$ is elementary by strict kernel growth;
  - $f(g)$ acts trivially on $K_M/C$;
  - the Jordan lengths $h$ and $\lceil (h+1)/2\rceil$ force $h=2$;
  - $J(V_0^\xi)=J^2V_0$ then gives descent.

**§3a ($q=2$, $[T,T_N]\ne1$, $\xi\notin Q_0$). Correct.**
- Checked in order: $\alpha(Z)=Z_1$; $A'=\alpha(A')$; class two forced by $\gamma_3$-descent; $\Phi(A)\le C$; the involution-coset congruences; $Z\le A'$; $[A,x]\le A'$; and the final rank contradiction.
- Wording: an "involution in $B_i\setminus F$ by isomorphism" exists because isomorphic groups have equally many involutions, not because the isomorphism maps $F$ to $F$. The conclusion is unaffected.

**§3b ($q=2$, $A=T$). Correct.**
- $E\le R$ holds.
- For $u=2$, $R=L\cap Z(G_i)$ is intrinsic and $\alpha(R)=R$, so there is descent.

**§3c/3d ($q=2$, $|Q|=2$, commuting transport). Correct.**
- $J_M\ne J_N$ via the involution in $xhA$.
- $a\ne8$ by the abelian-maximal argument, and $a\ge4$ in general.
- For $a=4$, checked:
  - $x$ and $m$ act trivially on $A/T$;
  - $x^2\in T_NT$, $A'=[T_M,A]$, $m^2\in K_M$, $r_0\in T$, $M'\le T$, $N'\le T_N$;
  - $[x^2,h]\ne1$;
  - $Z=A'=Z_1=\gamma_3(B_i)$, giving descent.
- One step depends on $A=D\subseteq N$ and $N'\le T_N$: this gives $[A,t]\le T_N$. It holds.

**§4 ($q=4$, $A=T$). Correct.**
- $Q$ is elementary because a lift of $xT$ in $\Phi(D)\cap F\le\Phi(N)\cap F\le\alpha(T)$ would act with rank one.
- In the $|Q|=2$, $E\not\le R$ case, $K_M\cap W=R$, so §3's route to $Z\le E$ is not available here. The draft instead gets $Z\le E$ correctly from $1\ne[v,x]\in Z\cap E$.
- $[h,F]=[h,T]=Z=\alpha(Z)$ holds.
- The identities $Xr\in Z$, $Jr+Xs\in Z$ and $[h,m]=Js$ hold.
- Both alternatives then descend: $\gamma_3(B_i)$ nontrivial, or $[B_i',G_i]=Z$.

**§4a ($q=4$, $A=T$, $|Q|=2$, $E\le R$; claim $u\ge4$). Correct.**
- $u=2$ is impossible because $E\ne L$ are planes in $R$.
- $J(T)\le C$, $p\in L$, $E\cap L=\langle p\rangle$ and $z\in E$ all hold.
- $v\in C$: here $C=U=\Omega_1Z(M)$. Also $v\in T$ is an involution, and $[B',M]=1$ by transport of $[F',N]=1$.
- Case $z=p$. Every alternative descends:
  - If $\gamma_3(B_i)$ is nontrivial, it equals $\langle z\rangle$.
  - Otherwise $Xr=0$, so $Jr\in E\cap L=\langle z\rangle$, and $[B_i',G_i]$ descends if it is nontrivial.
  - Otherwise $\gamma_3(G_i)=\langle z,Js\rangle$. The three $Js$ add up to zero, since $J$ kills $[T,B]\le Z\le R$.
  - $\dim (JT\cap R)/L\le1$. This holds because $JT/L$ has dimension at most two, $J$ has rank one on $JT$, and $L\le\ker J$. Over $\mathbb F_2$, three classes summing to zero in a space of dimension at most one include a zero. So $\gamma_3(G_i)\le L=[K_i,G_i]$ on one line, which is an isomorphism-invariant property, hence on all lines.
  - Repeating the parity argument in $L/Z$ gives $\gamma_3(G_i)=Z=\alpha(Z)$, and descent.
- Case $z\ne p$, $u=3$:
  - $Jv\in Z\cap L=0$, so $B'\le R$. Transport gives $B'\cap E=\langle z\rangle$.
  - Hence $R=B'+E=E+L$ and $\alpha(R)=E+L=R$.
  - Intrinsic recovery when the third terms are nontrivial: $Js\in C$ is central in $B_i\le H$. So $r$ alone is not central, which gives $B_i'\cap Z(G_i)\subseteq\langle E,Js\rangle\cap C\cap Z(G_i)\le R$ by F8. This intersection contains $E$, and multiplying by $L$ gives $R$.
  - Intrinsic recovery otherwise, by the alternating-form argument. I recomputed the Pfaffians:
    - a functional nonzero on $p$ has Pfaffian $1$ on $(x,h,y_0,y_1)$;
    - a functional killing $p$ but not $z$ has Pfaffian $1$ on $(x,y_1,m,w)$, using $[x,w]=[y_1,w]=1$;
    - a functional killing $E$ gives the form $m\wedge(\lambda(r)x+\lambda(Js)h)$, of rank at most two.
    
    So $E$ is intrinsic and $R=E[K_i,G_i]$.

**§5 (remainder and arithmetic). Exhaustive. The arithmetic is correct after one addition.**
- Exhaustiveness:
  - $q=2$ (so $Q$ is elementary) splits by commuting or noncommuting transport, and the noncommuting case splits by $\xi\in Q_0$ or $\xi\notin Q_0$; the case $\xi\notin Q_0$ is excluded by §3a.
  - $q=4$ is everything not excluded by §2.
- Bullet 2:
  - $n\ge2$, because $\xi\in Q_0=f(Q)$ and $f(\langle\xi\rangle)=1$.
  - $c\ge c(\ker f^2)=4$, since $|\ker f^2|=4$ when $\xi\in Q_0$.
- Gaps to fill (minor):
  1. **$a\ne2$ is used but not stated.** It is needed for "$a=1$ or $a\ge4$" in bullet 3 and for bullet 2 when $a>1$. It is true: $T=C_D(A)\le A$ gives $T=Z(A)$, and $A/Z(A)$ cannot be cyclic of order two.
  2. **Bullet 2's arithmetic covers only $a=1$ explicitly** ($3+4+2+6$). For $a\ge4$ use $u\ge2$, which gives $2+4+2+6+2=16$.
- With these additions every bullet gives an exponent of at least 15.

## Closed sub-branches (valid closures)

1. $Q$ has a fully invariant subgroup $S\ne1$ with $f(S)=S$. In particular, a nontrivial fully invariant subgroup not containing $\xi$ is excluded, and either $Q$ is elementary or $\xi\in\Phi(Q)$.
2. $Q$ has a fully invariant cyclic subgroup of order at least 4. In particular, cyclic $Q$ forces $|Q|=2$.
3. $q=2$, $[T,T_N]\ne1$, $\xi\notin Q_0$ (§3a).
4. $q=2$, $A=T$, $u=2$ (§3b).
5. $q=2$, $|Q|=2$, commuting transport, $a\in\{1,2,4,8\}$ (§3c/3d together with $a\ne2$).
6. $q=4$, $A=T$, $Q$ non-elementary (§4).
7. $q=4$, $A=T$, $|Q|=2$, $E\not\le R$ (§4).
8. $q=4$, $A=T$, $|Q|=2$, $E\le R$, $u\le3$ (§4a).

## New open sub-branches (exhaustive remainder of `leaf_O2`)

- **O2-R1:** $q=2$, $Q$ elementary, $[T,T_N]=1$. Here $a\ge4$; if $n=1$ then $a\ge16$ and $J_M\ne J_N$.
- **O2-R2:** $q=2$, $Q$ elementary, $[T,T_N]\ne1$, $\xi\in Q_0$. Here $n\ge2$ and $c\ge4$; if $a=1$ then $E\le R$ and $u\ge3$.
- **O2-R3:** $q=4$, $Q$ elementary or noncyclic, with $\xi$ in every nontrivial fully invariant subgroup and no fully invariant cyclic subgroup of order at least 4. If $a=1$ then $Q$ is elementary. If also $n=1$ then $E\le R$ and $u\ge4$. If $a>1$ then $a\ge4$.

Each remainder branch satisfies $|P|\ge2^{15}$. This is a size bound only. Do not mark `leaf_O2` proved, and do not treat this bound as an order-dependent exclusion.

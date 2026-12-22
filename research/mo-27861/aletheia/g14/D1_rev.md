# D1 (revised) — Direct components: exact recursion, reduction to $p$-group or twisted $2$-orbits, and constraints on the twisted orbits

Revision of `D1_gen.md` after `D1_ver1.md` (verdict: fixable). The periodic
reduction and the twisted-orbit obstructions are unchanged. The repairs are:

* the tower sentence in (a) is an induction on nilpotent inputs only, and the
  $S_4\times C_2^2$ boundary shows the restriction is necessary;
* cancellation is proved for an arbitrary finite second factor, before any
  nilpotence claim about $F_A(N)$;
* the ordinary $p$-group direction of the biconditional is supplied by N1f
  Lemma R at $Q=1$;
* repeated elementary-divisor orders forbid a nonconstant twisted
  $2$-component, not every witness on that base;
* the check descriptions match what the scripts actually do.

## Notation

Write $G_{i+1}=\operatorname{Aut}G_i$. A tower is *periodic and nonconstant* if
$G_n\cong G_0$ for some $n\ge2$ and $G_1\not\cong G_0$. This is equivalent to
the existence of a witness for MO 27861, which can be taken to be $G_0$.

For a finite abelian group $A$ and a finite group $N$ put

$$
F_A(N):=\operatorname{Hom}(A,Z(N))\rtimes\operatorname{Aut}N ,
$$

where $\operatorname{Aut}N$ acts on $M=\operatorname{Hom}(A,Z(N))$ by
postcomposition, ${}^{\theta}u=\theta\circ u$. Write $\exp$ for the exponent,
$Z[k]=\{z\in Z:z^k=1\}$ and $\Omega_1(Z)=Z[p]$ for an abelian $p$-group $Z$.
Write $Z_\infty$ for the hypercentre (the last term of the upper central series).

Background from earlier rounds, used as cited:

- O5 = `g11/O5_gen.md`, in particular §1 (the kernel of the action on
  $G/Z_\infty(G)$ is $Z_\infty(\operatorname{Aut}G)$), §3 (prime separation),
  §4 eq. (3) and §§5–6.
- N1f = `g13/N1f_rev.md`, (a1), (c), and Lemma R in (d).

## Claim (Theorem D1)

**(a) Exact formula, cancellation, and nilpotent induction.** Let $K$ be a
finite complete group, $A=K/K'$ and $N$ a finite nilpotent group. Then

$$
\operatorname{Aut}(K\times N)\;\cong\;K\times F_A(N).
$$

Moreover $F_A(N)\cong\prod_p F_{A_p}(N_p)$ over the primes $p$.

If $N'$ is an **arbitrary** finite group and $K\times N\cong K\times N'$, then
$N'$ is nilpotent and $N\cong N'$. The proof does not assume nilpotence of
$N'$: it produces $N\cong Z_\infty(N')$ and $|N|=|N'|$, hence
$Z_\infty(N')=N'$.

Let $N_0$ be nilpotent and write $N_{j+1}$ for a group isomorphic to
$F_A(N_j)$, but only while $N_j$ is nilpotent. If $N_0,\ldots,N_{i-1}$ are
nilpotent, then

$$
\operatorname{Aut}^i(K\times N_0)\;\cong\;K\times N_i .
$$

The nilpotence hypothesis cannot be dropped. For $K=S_4$ and $N_0=C_2^2$ one
has $A=C_2$ and $F_A(N_0)\cong S_4$, so
$\operatorname{Aut}(K\times N_0)\cong S_4\times S_4$, but
$\operatorname{Aut}^2(K\times N_0)\cong S_4\wr C_2$ has a unique minimal
normal subgroup and therefore no direct factor $S_4$.

**(b) Reduction.** Let $(G_i)$ be a nonconstant periodic tower with
non-nilpotent members, all of whose covers are direct at every prime. Let
$K$, $Q=K/\gamma_\infty K$ and $N_i=Z_\infty(G_i)$ be as in O5. Then:

1. $G_i\cong K\times N_i$ with $K$ complete.
2. At each prime, $N_{i+1,p}\cong F_{Q_p^{\rm ab}}(N_{i,p})$, a $p$-group, with
   $Q_p^{\rm ab}=A_p$. Nilpotence of $F_A(N_i)$ is obtained from the
   cancellation in (a), not assumed in order to apply it.
3. Some prime $p$ has nonconstant $(N_{i,p})_i$. For every such prime, one of
   the following holds:
   - **Untwisted:** $A_p=1$. Then $(N_{i,p})$ is an ordinary nonconstant
     periodic Aut-tower of $p$-groups, so some $N_{i,p}$ is itself a
     $p$-group witness.
   - **Twisted:** $A_p\neq1$. Then $p=2$ and $(N_{i,2})$ is a nonconstant
     periodic orbit of $N\mapsto F_{A_2}(N)$ on $2$-groups.

Conversely, both branches produce a non-nilpotent all-direct witness:

* **Twisted branch.** Every nonconstant periodic $F_A$-orbit of $2$-groups,
  for any abelian $2$-group $A\neq1$, yields a witness $K\times N_0$ by the
  Dirichlet holomorph product below. Every term of the orbit is nilpotent, so
  the induction in (a) applies at every level.
* **Ordinary branch.** Let $(P_i)$ be a nonconstant periodic Aut-tower of
  $p$-groups. N1f Lemma R at $Q=1$ supplies a nontrivial complete $K$ with
  $\gamma_\infty(K)=K$. Then $K$ is perfect and non-nilpotent, $A=1$, and
  $K\times P_i$ is a nonconstant periodic tower with all covers direct.

So a non-nilpotent all-direct witness exists **iff** a $p$-group witness
exists or a nonconstant periodic twisted $2$-orbit exists. (If nilpotent
witnesses were counted as all-direct, $K=1$ would suffice for the ordinary
branch. That is not the reading used here.)

**(c) Constraints on a twisted 2-orbit.** Let $A\neq1$ be an abelian $2$-group
with $m=\exp A$, and let $N_0,N_1,\dots$ be a nonconstant periodic orbit of
$2$-groups with $N_{i+1}\cong F_A(N_i)$. Write $Z_i=Z(N_i)$ and
$B_i=\operatorname{Aut}N_i$.

1. **(Cited from O5 §5.)** Every $B_i$ is a $2$-group, and every $Z_i$ is
   noncyclic with constant exponent $2^b>m$. Moreover
   $\exp W_m(N_i)=2^b$, where
   $W_m(N)=\{\alpha\in Z(\operatorname{Aut}N):\alpha|_{Z(N)[m]}=1\}$.
2. **Twist rigidity.** $\operatorname{Aut}A$ embeds in
   $\operatorname{Aut}N_i$ for every $i$. Hence $\operatorname{Aut}A$ is a
   $2$-group, so in a decomposition
   $A\cong\bigoplus_j C_{2^{a_j}}$ the orders of the elementary divisors are
   **pairwise distinct**. Thus $A\cong C_2\times C_2$ or $C_4\times C_4$ cannot
   occur as the twist of a nonconstant $2$-orbit. This forbids a nonconstant
   twisted $2$-component for such an $A$. It does not forbid an all-direct
   witness on a base with $(K^{\rm ab})_2\cong C_2\times C_2$ whose nonconstant
   component is an ordinary cycle at another prime.
3. **Maximal member.** A member $N^*$ of maximum order satisfies

   $$
   |\operatorname{Hom}(A,Z(N^*))|\cdot|\operatorname{Aut}N^*|\le|N^*| ,
   $$

   hence $|\operatorname{Aut}N^*|\le|N^*|/4$. In particular $|N^*|\ge512$.
   For every member $N_i$ with $|\operatorname{Aut}N_i|\ge|N_i|$ (e.g.
   $|N_i|\le256$) we have $|N_{i+1}|\ge4|N_i|$.
4. **Every member.** Every member has order $\ge256$, improving O5's bound
   of $128$.

**What remains** for the all-direct case is exactly:

- **(R1)** $p$-group witnesses. These are the ordinary nilpotent problem,
  subject to O2/P1/P2. Each such witness produces non-nilpotent all-direct
  witnesses $K\times P_i$ as in (b), but does not remove (R1).
- **(R2)** Nonconstant periodic $F_A$-orbits of $2$-groups with
  $A\neq1$ having pairwise distinct elementary-divisor orders, all members of
  order $\ge256$, maximum member of order $\ge512$ with
  $|\operatorname{Aut}N^*|\le|N^*|/|\operatorname{Hom}(A,Z(N^*))|$, and the
  constraints of (c)1.

## Proof

### (a) The formula

Let $G=K\times N$. Since $K$ is complete it is centreless, so
$Z_\infty(K)=1$. As $N$ is nilpotent, $Z_\infty(G)=Z_\infty(K)\times
Z_\infty(N)=1\times N$ (the product formula for upper central series is proved
in the cancellation paragraph below). Hence $N$ is characteristic in $G$ and
$G/N\cong K$.

Let $R$ be the kernel of the restriction map
$r:\operatorname{Aut}G\to\operatorname{Aut}(G/N)\cong\operatorname{Aut}K$.

**Elements of $R$.** Let $\psi\in R$. Since $\psi$ induces the identity on
$G/N$, we have $\psi(k,1)=(k,u(k))$ for a function $u:K\to N$. Also
$\psi(1,n)=(1,\theta(n))$ with $\theta=\psi|_N\in\operatorname{Aut}N$.

- Multiplicativity on $K\times1$ makes $u$ a homomorphism.
- $(k,1)$ commutes with $(1,n)$, so $(k,u(k))$ commutes with every
  $(1,\theta n)$. Hence $u(k)\in Z(N)$.

So $u\in\operatorname{Hom}(K,Z(N))=\operatorname{Hom}(A,Z(N))$, because
$Z(N)$ is abelian. Conversely, for every
$u\in\operatorname{Hom}(K,Z(N))$ and $\theta\in\operatorname{Aut}N$, the map

$$
\psi_{u,\theta}(k,n)=(k,u(k)\theta(n))
$$

is a homomorphism, since $u(k)$ is central. It is injective, hence lies in
$R$. Composition gives

$$
\psi_{u,\theta}\psi_{u',\theta'}=\psi_{u\cdot(\theta\circ u'),\ \theta\theta'} .
$$

So $R\cong M\rtimes\operatorname{Aut}N=F_A(N)$ with the postcomposition
action.

**The inner part.** Let $I=\{c_{(k,1)}:k\in K\}$. Then $I\cong K$, since
$Z(K)=1$. Its image under $r$ is $\operatorname{Inn}K=\operatorname{Aut}K$,
because $K$ is complete. Hence $\operatorname{Aut}G=I R$. Also $I\cap R=1$,
since $c_k$ is trivial on $K$ only for $k=1$.

**$I$ and $R$ commute.** We have

$$
c_{(k,1)}\psi_{u,\theta}c_{(k,1)}^{-1}(k',n)
 =(k',u(k^{-1}k'k)\theta(n))=\psi_{u,\theta}(k',n),
$$

because $u$ factors through the abelian group $A$. Therefore
$\operatorname{Aut}G=I\times R\cong K\times F_A(N)$.

**Prime splitting.** $Z(N)=\prod_pZ(N_p)$ and
$\operatorname{Hom}(A,Z(N_p))=\operatorname{Hom}(A_p,Z(N_p))$. Also
$\operatorname{Aut}N=\prod_p\operatorname{Aut}N_p$, because Sylow subgroups
of $N$ are characteristic. Postcomposition respects these factorisations.
Hence $F_A(N)\cong\prod_p F_{A_p}(N_p)$. This is an identity of the
constructed semidirect products. It does not yet say that the factors are
$p$-groups.

### (a) Cancellation, without assuming nilpotence of the second factor

For finite groups $X$ and $Y$, $Z_k(X\times Y)=Z_k(X)\times Z_k(Y)$ for every
$k$. The case $k=1$ is the identity $Z(X\times Y)=Z(X)\times Z(Y)$. If it holds
for $k$, then

$$
(X\times Y)/Z_k(X\times Y)\;\cong\;(X/Z_k(X))\times(Y/Z_k(Y)),
$$

so the centre of the quotient is
$Z_{k+1}(X)/Z_k(X)\times Z_{k+1}(Y)/Z_k(Y)$, and the preimage is
$Z_{k+1}(X)\times Z_{k+1}(Y)$. Stabilising gives
$Z_\infty(X\times Y)=Z_\infty(X)\times Z_\infty(Y)$.

Now let $K$ be complete, $N$ nilpotent, and $N'$ arbitrary finite, with
$K\times N\cong K\times N'$. Completeness gives $Z(K)=1$, hence $Z_\infty(K)=1$,
so $Z_\infty(K\times N')=Z_\infty(N')$. Nilpotence of $N$ gives
$Z_\infty(K\times N)=N$. An isomorphism preserves hypercentres, so
$N\cong Z_\infty(N')$. Comparing orders, $|N|=|N'|$, hence
$Z_\infty(N')=N'$: $N'$ is nilpotent and $N\cong N'$.

(The converse implication, $N\cong N'\Rightarrow K\times N\cong K\times N'$, is
immediate. On a periodic tower one can also identify $R$ with the next
hypercentre by O5 §1, since $R$ is the kernel of the action on
$G/Z_\infty(G)$. That route is not required for the argument below.)

### (a) Induction, and why nilpotence is necessary

Proceed by induction on $i$. The case $i=0$ is the given decomposition. If
$N_0,\ldots,N_{i-1}$ are nilpotent, the inductive hypothesis gives
$\operatorname{Aut}^{i-1}(K\times N_0)\cong K\times N_{i-1}$ with $N_{i-1}$
nilpotent, and one application of the formula gives
$\operatorname{Aut}^i(K\times N_0)\cong K\times F_A(N_{i-1})\cong K\times N_i$.
Nothing is claimed about $\operatorname{Aut}^{i+1}$ unless $N_i$ is itself
nilpotent.

**Boundary.** Let $K=S_4$ and $N_0=V_4=C_2^2$. Then $A=C_2$,
$\operatorname{Hom}(C_2,V_4)\cong V_4$ and $\operatorname{Aut}(V_4)\cong S_3$,
with the postcomposition action the natural isomorphism $S_3\cong\mathrm{GL}(2,2)$.
Thus $F_A(N_0)\cong V_4\rtimes S_3\cong S_4$, and the formula yields
$\operatorname{Aut}(K\times N_0)\cong S_4\times S_4$. The group $S_4$ is not
nilpotent, so the induction stops.

The second step is not an application of the formula. The group $S_4$ is
complete ($Z(S_4)=1$ and $\operatorname{Aut}S_4=\operatorname{Inn}S_4$) and
directly indecomposable (it has a unique minimal normal subgroup $V_4$). By
Krull–Remak–Schmidt, every automorphism of $S_4\times S_4$ permutes the two
factors. After composing with the swap if needed, it preserves each factor,
hence is a pair of automorphisms of $S_4$. Therefore

$$
\operatorname{Aut}(S_4\times S_4)\;\cong\;(S_4\times S_4)\rtimes C_2
\;=\;S_4\wr C_2 .
$$

Write $B=S_4\times S_4$, let $\tau$ be the swap, and let $W=B\rtimes\langle\tau\rangle$.
Let $U=V_4\times V_4$. Then $C_{S_4}(V_4)=V_4$, because $S_4/V_4\cong S_3$ acts
on $V_4\cong C_2^2$ as $\mathrm{GL}(2,2)$. Hence $C_B(U)=U$. An element
$(x,y)\tau$ conjugates $(a,b)$ to $(xbx^{-1},yay^{-1})$, which cannot equal
$(a,b)$ for every $(a,b)\in U$. Thus $C_W(U)=U$. The conjugation action of
$S_4$ on the three nonzero vectors of $V_4$ is transitive. If $X\le U$ is
nontrivial and $W$-invariant and $(a,b)\in X$ with $a\ne1$, the conjugates by
$S_4\times1$ include every $(a',b)$ with $a'\ne1$, and products of two of
those fill $V_4\times1$; applying $\tau$ then fills $U$. If $a=1$, then
$b\ne1$ and the other factor is used first. So $U$ is minimal normal in $W$.
If $M$ is any minimal normal subgroup of $W$, then $M\cap U$ is normal in $W$.
It cannot be trivial, for then $[M,U]\le M\cap U=1$, so $M\le C_W(U)=U$.
Hence $M=U$.

A direct product of two nontrivial finite groups has at least two minimal
normal subgroups. Therefore $W$ has no direct factor $S_4$. This is the
required counterexample to an unrestricted tower sentence. It is not periodic.

### (b) Reduction

**Part 1.** By O5 §6 (equivalently N1f (c)), if every component of the
periodic tower is direct, then $G_i\cong K\times H_i$ with $K$ complete and
$H_i=Z_\infty(G_i)$ nilpotent. So $N_i=H_i$.

**Part 2.** Each $N_i$ is nilpotent by definition, so the formula in (a)
applies at every level and gives $\operatorname{Aut}(G_i)\cong K\times F_A(N_i)$,
where $F_A(N_i)$ is the constructed semidirect product. Part 1 at level $i+1$
gives the same automorphism group as $K\times N_{i+1}$ with $N_{i+1}$
nilpotent. Cancellation, applied with the nilpotent factor $N_{i+1}$ and the
arbitrary factor $F_A(N_i)$, yields that $F_A(N_i)$ is nilpotent and
$N_{i+1}\cong F_A(N_i)$. Only after that identification do we use nilpotence
of the successor.

Here $A=K/K'=Q^{\rm ab}$, because $\gamma_\infty K\le K'$ and
$K/\gamma_\infty K=Q$. Prime splitting decomposes the nilpotent group
$N_{i+1}$ as $\prod_p F_{A_p}(N_{i,p})$. O5 §3, applied to this periodic
tower, shows that each factor is a $p$-group: when $A_p=Q_p^{\rm ab}\ne1$, by
the shears argument; when $A_p=1$, the factor is $\operatorname{Aut}N_{i,p}$,
and cyclic foreign factors are excluded there. (Nilpotence of the factor alone
does not give the prime-by-prime statement.) By uniqueness of Sylow subgroups,
$N_{i+1,p}\cong F_{A_p}(N_{i,p})$.

**Part 3.** If every sequence $(N_{i,p})_i$ were constant, then $N_1\cong N_0$
and $G_1\cong G_0$ by cancellation. So some prime $p$ is nonconstant.

- **$A_p=1$.** Then $N_{i+1,p}\cong\operatorname{Aut}N_{i,p}$. Choose $i$
  with $N_{i+1,p}\not\cong N_{i,p}$. Periodicity gives
  $\operatorname{Aut}^n N_{i,p}\cong N_{i,p}$, so $N_{i,p}$ is a $p$-group
  witness.
- **$A_p\ne1$.** Then $p=2$ by O5 §5. The argument there: $M\neq1$ is abelian,
  and inversion on $M$, fixing $B$, is a $B$-equivariant automorphism of
  $M\rtimes B$ of order $2$, which is impossible for odd $p$ one step later.
  Trivial input is fixed, so a varying twisted component has $M\neq1$
  throughout.

**Converse, twisted branch.** Let
$A\cong\bigoplus_{j=1}^r C_{2^{a_j}}$ with $a_j\ge1$. By Dirichlet's theorem,
choose distinct odd primes $q_j\equiv1+2^{a_j}\pmod{2^{a_j+1}}$, so that
$v_2(q_j-1)=a_j$. Let $K=\prod_j\operatorname{Hol}(C_{q_j})$.

Each $H_q=\operatorname{Hol}(C_q)=C_q\rtimes C_{q-1}$ is centreless and
complete. To see this, let $\alpha\in\operatorname{Aut}H_q$.

1. $\alpha$ preserves $C_q=F(H_q)$.
2. The complements of $C_q$ are conjugate by Schur–Zassenhaus. After
   composing with an inner automorphism, $\alpha(C_{q-1})=C_{q-1}$.
3. $\alpha|_{C_q}$ is $x\mapsto x^s$, which is conjugation by an element of
   $C_{q-1}=\operatorname{Aut}C_q$. Composing again, we may assume
   $\alpha|_{C_q}=1$.
4. Then, for $h\in C_{q-1}$, $\alpha(h)$ and $h$ act equally on $C_q$. Since
   $C_{H_q}(C_q)=C_q$, we get $\alpha(h)\in hC_q\cap C_{q-1}=\{h\}$.

So $\alpha$ is inner.

The $H_{q_j}$ are centreless, directly indecomposable (a decomposition would
have a factor centralising the unique minimal normal subgroup $C_q$, which is
self-centralising) and pairwise non-isomorphic. Hence
$\operatorname{Aut}K=\prod\operatorname{Aut}H_{q_j}=K$ by
Bidwell–Curran–McCaughan, inducting on the number of factors and using
Krull–Remak–Schmidt to exclude a common direct factor. So $K$ is complete.

Also $K^{\rm ab}=\prod_j C_{q_j-1}$, since $H_q'=C_q$ for odd $q$. Hence
$(K^{\rm ab})_2\cong A$. Odd primary components of $K^{\rm ab}$ have zero
$\operatorname{Hom}$ into a $2$-group centre, so
$F_{K^{\rm ab}}(N_i)=F_A(N_i)$ for $2$-groups $N_i$.

Every $N_i$ is a $2$-group, hence nilpotent. The restricted induction gives
$\operatorname{Aut}^i(K\times N_0)\cong K\times N_i$. Re-index the orbit so
that $N_1\not\cong N_0$. Cancellation then gives
$\operatorname{Aut}(K\times N_0)\not\cong K\times N_0$, while periodicity of
the orbit gives $\operatorname{Aut}^n(K\times N_0)\cong K\times N_0$. Thus
$K\times N_0$ is a non-nilpotent witness with all components direct.

**Converse, ordinary branch.** Let $P_0$ be a $p$-group with
$\operatorname{Aut}^n P_0\cong P_0$ and $\operatorname{Aut}P_0\not\cong P_0$
for some $n\ge2$, and write $P_{i+1}=\operatorname{Aut}P_i$. O5 §§1 and 3
give that the whole cycle consists of $p$-groups: the hypercentral quotient
of a nilpotent group is trivial, and primes separate, so there is no foreign
cyclic factor. (In particular $D_8$ is a fixed point, not an input to this
construction.)

Apply N1f Lemma R to the trivial nilpotent group $Q=1$. It supplies a
nontrivial complete group $K$ with $K/\gamma_\infty(K)\cong1$. Then
$\gamma_\infty(K)=K$, so $K$ is perfect, $A=K/K'=1$, and $K$ is
non-nilpotent (the last lower-central term of a nilpotent group is trivial).
The group $F_1(P_i)$ is exactly $\operatorname{Aut}P_i$, because
$\operatorname{Hom}(1,Z(P_i))$ is trivial.

Each $P_i$ is nilpotent, and $\operatorname{Aut}P_i\cong P_{i+1}$ is again
nilpotent. The restricted induction therefore applies at every level:

$$
\operatorname{Aut}(K\times P_i)\;\cong\;K\times\operatorname{Aut}P_i
\;\cong\;K\times P_{i+1}.
$$

Hence $\operatorname{Aut}^n(K\times P_0)\cong K\times P_n\cong K\times P_0$,
while $\operatorname{Aut}(K\times P_0)\cong K\times P_1\not\cong K\times P_0$
by cancellation. The base $Q$ is trivial, so the O5 cover of $K\times P_i$ is
the direct product: every component is direct. This is the ordinary direction
of the biconditional.

### (c) Constraints on a twisted 2-orbit

Throughout, $Y=N_{i+1}=M\rtimes B$, where $M=\operatorname{Hom}(A,Z_i)$ and
$B=B_i$.

**(c)1.** This is O5 §5 verbatim; its argument applies to any orbit
$N_{i+1}\cong F_A(N_i)$ of $2$-groups:

- $B_i\le N_{i+1}$ is a $2$-group.
- $Z(Y)=M^B\times W_m(N_i)$ (eq. (4) there).
- $\exp Z$ is constant.
- The alternative $\exp Z\le m$ forces $N=C_2$ and a constant orbit.
- Hence $2^b=\exp Z>m\ge\exp M^B$, so $\exp W_m(N_i)=\exp Z(N_{i+1})=2^b$,
  and $Z(N_{i+1})\supseteq M^B\ne1$ together with $W_m\ne1$ is noncyclic.

The centre formula is re-verified in D1_check1 and the screen. Its proof: if
$(u,b)$ is central then, testing against $(v,1)$, $b$ acts trivially on $M$;
testing against $(0,c)$ gives $u\in M^B$ and $b\in Z(B)$. The union of images
of maps $A\to Z$ is $Z[m]$, because $A$ surjects onto $C_m$.

**(c)2.** For $\sigma\in\operatorname{Aut}A$, let $\sigma$ act on $M$ by
precomposition, $\sigma\cdot u=u\circ\sigma^{-1}$. This commutes with
postcomposition by $B$. Hence

$$
\mu_\sigma(u,b)=(\sigma\cdot u,b)
$$

is an automorphism of $Y=M\rtimes B$. Indeed

$$
\mu_\sigma\big((u,b)(v,c)\big)=(\sigma u+\sigma(bv),bc)=(\sigma u+b(\sigma v),bc)
=\mu_\sigma(u,b)\mu_\sigma(v,c),
$$

and $\mu_\sigma$ is bijective. The map $\sigma\mapsto\mu_\sigma$ is a
homomorphism. It is injective: $Z_i$ is an abelian $2$-group of exponent
$2^b\ge m$, so it contains a cyclic subgroup $C_m$. The homomorphisms
$A\to C_m\le Z_i$ separate the points of $A$ (duality of finite abelian
groups). So if $\sigma\ne1$, pick $a$ with $\sigma^{-1}a\ne a$ and $u$ with
$u(\sigma^{-1}a)\ne u(a)$; then $\sigma\cdot u\neq u$.

Thus $\operatorname{Aut}A\hookrightarrow\operatorname{Aut}N_{i+1}=B_{i+1}$,
which is a $2$-group by (c)1. If two elementary divisors have the same order
$2^e$, then $\operatorname{Aut}A$ contains $\mathrm{GL}_2(\mathbf Z/2^e)$,
acting on that summand and fixing the others. That group contains

$$
\begin{pmatrix}0&1\\-1&-1\end{pmatrix},
$$

of order $3$, since $X^2+X+1$ annihilates it and
$X^3-1=(X-1)(X^2+X+1)$. It is not the identity, even modulo $2$. This
contradicts $\operatorname{Aut}A$ being a $2$-group. So the orders
$2^{a_j}$ are pairwise distinct.

The obstruction is only to a nonconstant twisted $2$-component with that $A$.
An ordinary component at a prime not dividing $|A|$ is an untwisted Aut-tower
and is not affected.

**(c)3.** $|N_{i+1}|=|M|\,|B_i|$. If $N_i=N^*$ has maximum order, then
$|N_{i+1}|\le|N^*|$, which gives the displayed inequality.

$A\ne1$ has a summand $C_{2^a}$, $a\ge1$. Then
$|\operatorname{Hom}(A,Z^*)|\ge|Z^*[2^a]|\ge|\Omega_1 Z^*|\ge4$, because
$Z^*$ is noncyclic by (c)1. Hence $|\operatorname{Aut}N^*|\le|N^*|/4<|N^*|$.

Every $N_i$ is a noncyclic $2$-group (its centre is noncyclic). By
D1_check3, every noncyclic $2$-group of order $\le256$ has
$|\operatorname{Aut}N|\ge|N|$. Hence $|N^*|\ge512$. For any member with
$|B_i|\ge|N_i|$, the same count gives $|N_{i+1}|\ge4|N_i|$.

**(c)4.** By (c)1 and $W_m\subseteq W_2$ (since $Z[m]\supseteq\Omega_1 Z$ for
$m\ge2$), every member $N$ satisfies the **first filter**:

- $N$ is a noncyclic $2$-group with $\operatorname{Aut}N$ a $2$-group;
- $Z(N)$ is noncyclic with $\exp Z(N)\ge4$ (since $>m\ge2$);
- $\exp W_2(N)\ge\exp Z(N)$, where
  $W_2(N)=\{\alpha\in Z(\operatorname{Aut}N):\alpha|_{\Omega_1 Z(N)}=1\}$.

D1_check_member, re-run by the revised screen from scratch (now including
order $8$), shows:

- No $2$-group of order $8$, $16$, $32$ or $64$ passes the first filter.
  Order $8$ contributes one pre-$W_2$ candidate, $C_4\times C_2$, which fails
  $W_2$. This agrees with O5's twist check.
- Exactly $11$ groups of order $128$ pass it: $(128,i)$ for
  $i\in\{45,46,47,54,55,62,70,107,109,841,846\}$. All have
  $Z\cong C_2\times C_4$, so $\exp Z=4$.

Suppose such an $N$ were a member. Then $m<4$, so $m=2$, and by (c)2
$A\cong C_2$ (the only abelian $2$-group of exponent $2$ with distinct
elementary-divisor orders). Its successor
$Y=F_{C_2}(N)=Z(N)[2]\rtimes\operatorname{Aut}N$ is again a member, with
$\exp Z(Y)=4$ by (c)1, so it must pass the first filter. D1_check_next, and
the screen, compute $Y$ for all $11$ and find that every one fails:

- for $4$ of them, $\operatorname{Aut}Y$ is not a $2$-group;
- for $7$ of them, $\exp W_2(Y)=2<4=\exp Z(Y)$.

Hence no member has order $\le128$. Since all members are $2$-groups, every
member has order $\ge256$. $\square$

## Computational checks

All scripts are in `g14`. Run them with
`timeout -s KILL 900 gap -q -b -o 8g <script>` from the `g14` directory.
The revised screen is `D1_screen.g`; its log is `D1_rev_screen.out`
(`SCREEN PASS`, about $139$ s CPU). The run recorded $38$ formula tests,
$84$ centre tests, $52$ divisibility pairs with $8$ omitted for
$|F_A(N)|>4096$, $441$ pre-$W_2$ candidates at orders $8$–$128$, equal to the sum of the
verifier's per-order counts $1+1+8+47+384$, of which only the $11$ groups of order $128$
survive and all die at the successor, $|Aut^2(S_4\times V_4)|=1152$ with
unique minimal normal of order $16$, and $M_{11}$ complete and perfect.

The screen tests consequences of the revised claim. It does not replace the
algebraic proofs of cancellation, prime separation, Lemma R, or the logical
biconditional.

- **`D1_screen.g`.** Self-contained. It re-tests:
  1. formula instances for complete $K$ and nilpotent $N$, skipping a pair
     when the predicted order is $>2000$ or in $\{512,1024,1536\}$ (so
     `IdGroup` applies);
  2. centre-formula instances, comparing orders $|Z(F_AN)|=|M^B|\,|W_m|$;
  3. a **divisibility consequence** of (c)2, not the embedding itself: for
     $A\in\{C_2^2,C_4^2\}$ and pairs $(A,N)$ with $N$ a noncyclic $2$-group of
     order $\le32$, $\operatorname{Aut}N$ a $2$-group and
     $\exp Z(N)\ge\exp A$, omitting $|F_A(N)|>4096$, one has
     $3\mid|\operatorname{Aut}F_A(N)|$;
  4. $|\operatorname{Aut}N|\ge|N|$ for all noncyclic $2$-groups of order
     $\le64$, recomputed (this is the part of (c)3 the screen certifies by
     itself; orders $128$ and $256$ remain with D1_check3);
  5. the member elimination for orders $8$ through $128$, recomputed from
     scratch: the first filter leaves only the $11$ groups of order $128$
     listed above, and all are killed at the successor;
  6. dual faithfulness, the embedding ingredient of (c)2: $\operatorname{Aut}A$
     acts faithfully on $\operatorname{Hom}(A,C_m)$ when $m\ge\exp A$, and the
     action on $\operatorname{Hom}(A,C_2)$ has nontrivial kernel when
     $\exp A>2$; also $\operatorname{Aut}A$ is a $2$-group if and only if the
     elementary-divisor orders in the tested list are pairwise distinct;
  7. the nilpotence boundary: $\operatorname{Aut}(S_4\times V_4)\cong S_4\times S_4$,
     while $\operatorname{Aut}(S_4\times S_4)$ has order $1152$ and a unique
     minimal normal subgroup of order $16$, whereas $S_4\times S_4$ has at
     least two;
  8. the hypercentre identity used in cancellation, including non-nilpotent
     second factors, and the resulting non-isomorphism
     $K\times N\not\cong K\times N'$ when $|N|=|N'|$ but
     $N\not\cong Z_\infty(N')$;
  9. ingredients of the ordinary converse that are small enough to compute:
     $D_8$ is a fixed point (so it is not a $p$-group witness);
     $\operatorname{Aut}(M_{11})=M_{11}$ and $M_{11}$ is perfect, so a
     concrete complete group with $Q=1$ exists; and $F_1(P)=\operatorname{Aut}P$
     on the tested $p$-groups. Lemma R itself is cited, not recomputed.

- **`D1_check1.g` → `D1_check1.out`: `CHECK1 PASS`.**
  - Formula (a) on $43$ pairs. Of these, $39$ are compared by `IdGroup` and
    $4$ by `IsomorphismGroups`, at predicted orders $1536$, $2016$, and
    $2304$ (twice). The cap is on the predicted output, not the input.
  - The pairs are $K\in\{S_3,S_4,F_{20},F_{42},S_3\times S_4\}$ and
    $N\in\{C_2,C_4,C_2^2,D_8,Q_8,C_2\times C_4,C_3,C_6,C_4^2,C_2\times D_8,C_{12}\}$,
    subject to that cap. Mixed primes occur, for example $F_{42}$ with
    $A=C_2\times C_3$ and $N=C_6,C_{12}$.
  - The centre formula was checked on $105$ pairs
    ($A\in\{C_2,C_4,C_2\times C_4,C_2^2,C_8\}$, all groups of order $4$, $8$
    and $16$).
  - Re-run by the verifier (`D1_ver1.md`): `CHECK1 PASS`.

- **`D1_check3.g` → `D1_check3.out`: `CHECK3 PASS`.**
  - Reads the round-7 $|\operatorname{Aut}|$ census for orders $4$–$256$.
    Every noncyclic $2$-group has $|\operatorname{Aut}N|\ge|N|$.
  - Equality holds exactly for $(8,2),(8,3),(16,5),(16,6),(16,8),(32,11),
    (32,16),(32,17),(64,31),(64,50),(64,51),(128,133),(128,159),(128,160),
    (256,502),(256,537),(256,538)$.
  - The census was re-verified by direct `AutomorphismGroup` computation for
    all groups of order $\le64$, and at orders $128$ and $256$ by the equality
    cases plus $150$ draws **with replacement**, giving $148$ and $153$
    distinct recomputations. The `cyc` rows are exactly the cyclic groups
    $(n,1)$.
  - The verifier's separate Python read of all $58{,}759$ census rows for
    orders $4$ through $256$ found minimum ratio $1$ on noncyclic inputs
    except $3/2$ at order $4$. That is a census audit, not a fresh computation
    of $56{,}092$ automorphism groups.

- **`D1_check_member.g`.** Needs `D1n`, `D1lo` and `D1hi` set before `Read`.
  - Applies the first filter, with candidates selected from the census by
    $|\operatorname{Aut}N|$ a power of $2$. Census mismatches: $0$.
  - Results: $1$, $8$ and $47$ candidates at orders $16$, $32$ and $64$, with
    $0$ survivors. At order $128$ there were $384$ candidates and the $11$
    survivors listed above.
  - Exploratory runs at order $256$ (`D1_check_member_256_*.out`) are not used
    in the proof.

- **`D1_check_next.g` → `D1_check_next.out`.** `killed 11 of 11`, with the
  reasons listed in (c)4. The verifier re-ran this script with the same
  reasons.

- **`D1_ver1.g` → `D1_ver1.out`: `VER1 PASS`.** Independent of the generator's
  semidirect-product code: among $2{,}669$ groups of order $2^k$ for
  $k\le7$, the pre-$W_2$ candidate counts were $0,0,0,1,1,8,47,384$, exactly
  the $11$ claimed IDs survived, and the successor split was $4$ with a
  non-$2$-group automorphism group and $7$ with $W_2$ of exponent $2$.

## Relevance

The brief asked about the remaining non-nilpotent case: periodic towers
$K\times_Q P_i$ with every component direct. D1 settles its structure, with
the tower induction restricted to the nilpotent inputs that actually occur
there.

**Structure.** In this case the tower is $K\times N_i$ with $K$ complete and
every $N_i$ nilpotent. The kernels evolve by the explicit, prime-local
recursion
$N_{i+1,p}=\operatorname{Hom}(Q_p^{\rm ab},Z(N_{i,p}))\rtimes\operatorname{Aut}N_{i,p}$.

**Reduction.** A non-nilpotent all-direct witness exists if and only if either

- a $p$-group witness exists (untwisted primes; the witness $K\times P_i$ is
  then built by N1f Lemma R at $Q=1$), or
- a nonconstant periodic twisted $2$-orbit of $F_A$ exists, for which every
  abelian $2$-group $A$ is realisable by a complete $K$.

Together with N1f (nondirect components force order $\ge9216$), any
non-nilpotent witness of order $<9216$ reduces to (R1) or (R2).

**Obstructions on twisted orbits.**

- (c)2 forces pairwise distinct elementary-divisor orders. It excludes a
  nonconstant twisted $2$-component for that $A$, not an independent ordinary
  component at another prime.
- (c)3 forces a large member with $|\operatorname{Aut}N^*|\le|N^*|/4$, so
  $|N^*|\ge512$.
- (c)4 raises the per-member order bound from $128$ (O5) to $256$.

**Next steps.**

- For (R2): enumerate the order-$256$ first-filter survivors and test their
  successors, as in D1_check_next. If all die, every member has order
  $\ge512$.
- Combine (c)3 with P1/P2-type extremal arguments on $N^*$ with the twisted
  inequality $|\operatorname{Hom}(A,Z^*)|\,|\operatorname{Out}N^*|\le|Z^*|$.
  This follows from (c)3 and $|N^*/Z^*|=|\operatorname{Inn}N^*|$.

# MO 163306 — round 13, NO, draft 2

**Partial disproof only.** We work conditionally on the earlier lower bound (`r11_no/draft_2.md`, Theorem 18 and its stated inputs). The new exclusions below do not prove the bound $16384$. All paths in citations are relative to `aletheia`, except paths starting with `cosci`, which are relative to `mo-163306`. No classification of the ambient groups of order $8192$ is assumed.

## 1. Conventions and scope

A witness has normal isomorphic kernels $M,N$ in a finite 2-group $P$, with $P/M=C_4$, $P/N=V=C_2^2$ and isomorphic preimages $G_v$ of the three lines $\langle v\rangle$ in $V$. We assume throughout **a least witness of order 8192**, unless explicitly saying “every witness”. This applies to every witness at 8192 conditional on the earlier bound. In particular we can use:

* `r1_no/draft_1.md`, Theorem 4; `r9_no/draft_2.md`, Lemmas 1, 3, 4 and Proposition 3a; `cosci/c2/test2/report.md`, H2.3–H2.5. Thus $P=MN$, $D=M\cap N$, $P/D=C_4\times V$, $N=D\langle t\rangle$ with $tD$ generating the first factor, and there are involutions $g_v=m_v t^{2\epsilon_v}$ on each exterior line, $m_v\in M$, $\epsilon_v=0,1$. The action on $E$ below is faithful. We need no extra assumption about escaping central involutions or a cycling automorphism.
* **Descent (least witness; `r11_no/draft_2.md`, Lemma 1).** Suppose $I\ne1$ is literally the same subgroup of $P$ given by a rule on both kernels and by a possibly different rule on all three overgroups. Each rule must commute with isomorphisms. Then $I\le D$ is characteristic in $N$, hence normal in $P$. Any isomorphisms between the kernels and among the overgroups descend to the corresponding quotients. The quotients of $P/I$ by the two new kernels are unchanged, and the three intermediate groups are exactly $G_v/I$. This contradicts least order. **Monotone descent** uses the additional fact that if the overgroup rule takes the value $I$ also on $N$ and is monotone under inclusions, equality on one $G_v$ suffices: the other two values contain $I$ and have the same order. We never infer isomorphism of quotients from normality alone.
* The size reductions of `r12_no/draft_2.md`, §§6–9, with the corrections in `r12_no/review_2.md`, including the latter's exclusion of O5-2 (use $[d,xy]=[d,y][d,x]^y$ for product lifts). In particular $d(F)\ge3$. For the five-dimensional cases we use the actual module calculation of **r11 Lemma 2** up to, but not including, the order-dependent exclusion of row 9: if $pq\ne0$ it is the presence of a vector with nonzero top coordinate in $E$ that distinguishes row 9. For O3 the regular alternative is excluded by the exhaustive lift check `r12_no/audit_l31.g`, `audit_l31.out` (64 triples; image orders 8,4,8). We do not use the defective steps in the r12 consolidation.

Notation:
$$
H=M',\quad F=N',\quad J=H\cap F,\quad X=P',\quad X_0=HF,\quad
A=\Phi(M),\quad B=\Phi(N),\quad C_v=G_v'.
$$
Write $Y=N/F$, $Z=D/F$, $Y_M=M/H\simeq Y$, $U=D/H$, $W=N/B$, $E=DB/B$. Use $\pi:Y\to W$, $\eta_v=v-1$ on $Y$, $\delta_v$ the induced difference on $W$, $I_v=\delta_v W$, $L=\sum I_v$, $S=\sum\delta_v E$, $r=\dim I_v$, $Q=X_0/F$. Set $\Delta=\tau-1$ on $Y_M$ where $\tau$ is conjugation by $t$. Commutation means $[x,y]=x^{-1}y^{-1}xy$. In particular $[x^2,y]=[x,y]^x[x,y]$, $[x,y^2]=[x,y][x,y]^y$. Group products in elementary abelian sections may be written additively.

### Lemma 1 (least witness; working identities)

We have
$$
\begin{gathered}
D'\le J,\quad [F,M],[H,N]\le J,\quad
C_v/F=\eta_vY,\quad \eta_vZ\le Q,\quad
X/F=Q+\sum_v\eta_vY,\quad \pi Q=S,\quad\pi(X/F)=L,\\
X/H=\Delta Y_M,\quad X_0/H=\Delta U\simeq F/J,\quad
\dim L=1+\dim\pi_M(\Delta Y_M),\quad \dim S=1+\dim\pi_M(\Delta U),
\end{gathered}
$$
where $\pi_M$ reduces modulo $2Y_M$. Define
$$
R(B_0)=[B_0',B_0]\Phi(B_0'),\quad K=R(N),\quad K_M=R(M),\quad
C=J\cap K,\quad m=\dim F/K.
$$
Then $|K|=|K_M|>1$ and $KH/H=\Delta^2 U+2\Delta U$. With the exterior involution $g_v\in G_v\setminus N$ on each direction (least witness; `cosci/c3/test2/report.md`, H6, L0),
$$
R(G_v)=[C_v,N]\Phi(C_v).
$$
Commutation defines alternating pairings on $W$ and $M/A$ into $F/K$ and $H/K_M$, respectively. Their values span; the resulting spaces of scalar alternating forms are carried to each other by the same kernel isomorphism. In particular the ranks, the dimensions of the images of contraction at corresponding vectors, and the restrictions to corresponding intrinsic subspaces agree.

**Proof.** $F,H\le D$ and both are normal. In $G_v/F$, $P/H$, $N/H$ the indicated abelian normal subgroups have cyclic quotients, giving the difference images. Use $P'=HF[M,N]$ and $[D,M]\le H$; the remaining projection and rank identities are precisely r9 Lemma 3 and Proposition 3a. Modulo $H$ the subgroup $F$ has image $\Delta U$ and $D$ is abelian, giving the formula for $KH/H$. If $K=1$, then $F$ is elementary and central in $N$, excluded by `r4_no/review_2.md`, “Further theorem: no class-at-most-two kernels with elementary abelian derived groups.” For the involution hypothesis, the three exterior counts agree; if zero, all involutions lie in $N$, hence also in $M$ by counts. The nontrivial subgroup generated by all involutions then gives descent. Modulo $[C_v,N]$, the exterior involution changes elements of $N$ by factors central in $N$, so fixes $F$; it inverts each $[n,g_v]$, giving the formula for $R(G_v)$. Modulo $R$ the derived subgroup is central elementary, so commutation is biadditive and kills squares, proving the assertions on forms. The rules $\Phi$ and $R$ are monotone since $\Phi$ in finite 2-groups is generated by squares. $\square$

**Conventions used below (least witness).** Transport means applying one isomorphism $\theta:M\to N$ to the indicated intrinsic groups or maps. Thus $\theta(A)=B$, $\theta(H)=F$, $\theta(K_M)=K$, and $\theta([x,y])=[\theta x,\theta y]$ intertwines both the pairing arguments and its values. For instance $\theta$ identifies the two spaces of scalar forms by pullback, and carries the common radical (the intersection of the radicals) to its counterpart. We do **not** assume $\theta$ preserves $D,J$ or the chosen lifts. On the overgroups use an isomorphism $G_v\to G_w$ the same way. Faithfulness on $E$ means that for each $v\ne0$ some $d\in D$ has $\delta_v(dB)=[d,m_v]B\ne0$ (c2 H2.5). Whenever $\pi:Q\to S$ is injective this is equivalent to nonvanishing of the corresponding mixed map to $H/J$. If the action fixes $S$, the three restrictions to $E$ add, by $\delta_{v+w}=\delta_v+\delta_w+\delta_v\delta_w$.

For O1 and O2, $Y=C_4\times C_2^{n-1}$ with $n=4,5$ respectively, $Z$ is elementary, and $\pi$ identifies $Z$ with $E$ since the unique double line of $Y$ maps onto the double line of $Y/Z$. Here $C_v/F=I_v$ under that identification, so, writing $\beta$ for the pairing of $N$,
$$
 K\le R(G_v)\le F,\qquad R(G_v)/K=\langle\beta(I_v,W),q(I_v)\rangle,\qquad q(dB)=d^2K\quad(d\in D). \tag{1}
$$
Indeed representatives differ by $F$, central elementary modulo $K$, and the formula follows from Lemma 1; $q$ has polar form $\beta|_E$. Also $E_0(Y_0)=\{u\in Y_0:u^2\in Y_0'\}$ is characteristic, being the inverse image of the two-torsion in the abelianization. Here $E_0(N)=\langle D,t^2\rangle$, $L_v^*:=E_0(G_v)=\langle D,t^2,g_v\rangle$: in $N$ the square lies in $C_v$ precisely for even $t$-coordinate since $D/F$ is elementary and $C_v\le D$, and $g_v^2=1$. This also works in any later case with elementary $D/F$. No such identification is used in O3a or O4.

### Module split (least witness; O1, O2)

Here is a size-independent derivation of the rows used below. The differences $p,q_1$ for basis directions commute, square to zero and have common rank $r\le2$ with $p+q_1+pq_1$, since $\Phi(G_v)/B=I_v$ by the split extension modulo $B$. They take values in $E$; $\dim L\ge2$ by r9 Lemma 3. If $pq_1\ne0$, the vectors $u,pu,q_1u,pq_1u$ are independent whenever $pq_1u\ne0$ (apply $pq_1,p,q_1$). Each operator has rank two already on this subspace. At $n=5$, a complementary generator $c$ can be made fixed: write $pc=\alpha pu+\beta pq_1u$, $q_1c=\alpha q_1u+\gamma pq_1u$ using commutation, then add $\alpha u+\beta q_1u+\gamma pu$ to $c$. The space $L$ is the span of the last three orbit differences. If $E$ contains a vector with nonzero $u$-coordinate, its differences together with $pq_1u$ span $L$, so $S=L$ (O2c, row 9). Otherwise $E=L$ plus any fixed complement, and we may take $u=tB$. This gives O1r or O2b (row 7). In particular row 7 has the basis $(tB,a,b,h,c)$ with only $ptB=a$, $q_1tB=b$, $pb=q_1a=h$ nonzero; O1r omits $c$.

If $pq_1=0$, $L$ is fixed. Rank one requires two independent image lines and a common defining functional, since the sum has rank one. This functional is nonzero on $E$, so $S=L$ is a plane. At rank two, $L$ lies in every kernel, hence has dimension two or three. If two, $S=L$: otherwise all three $\delta_v(tB)$ have nonzero image in the same line $L/S$, impossible by additivity. This gives O1p or O2a rows 1–6. If three, then $n=5$ and $L$ is every kernel. On a generator of $E/L$ the three differences give distinct nonzero vectors by faithfulness, spanning a plane $S$. The map $v\mapsto\delta_v(tB)+S$ is a nonzero functional into $L/S$. Its kernel direction has $I_v=S$; the others meet $S$ in distinct lines. This is O2a row 8. These row groups are exhaustive, independently of $|F|$; no conclusion about the action on $J/K$ follows yet.

## 2. The order-eight images in O2 and O3

### Lemma 2 (least witness; O2c and O3b)

In both cases $X=X_0$, $|J|=4$, $Q$ is elementary of order eight and $[H,P]J/J$ in $H/J$ has dimension at most one. When nonzero, **each** $m_v$ has this same image on $H/J$. Moreover
$$
|KH/H|=4,\qquad A\le HK,\qquad [F,t^2]\not\le H .
$$

**Proof.** In O2c, $Z$ is elementary and embeds in $W$; $L=S$ is the radical of a regular four-dimensional summand (row 9 of r11 Lemma 2), of dimension three. On it the three differences all have the same image line, by the regular basis. In O3b, $Y=C_4^2\times C_2^2$, $Z=C_4\times C_2^2$, and $S=L=\pi(Z[2])$ is the fixed plane. Thus $Q=X/F=Z[2]$ and all differences on $Q$ have values in $2Z$, fixed pointwise. If the images $\eta_vY$ project injectively on one line they do so on all by equal orders and equal ranks, and all kill $Q$. Rank two always gives injectivity: otherwise $\eta_vY=Z[2]$ and $\eta_v^2=-2\eta_v=0$, whereas $Y/Z[2]\simeq C_4\times C_2$ has no elementary quotient of rank three. In the remaining rank-one case take $dF$ generating $Z$ modulo $Z[2]$. Then $\eta_v(dF)$ projects to the three nonzero vectors of $S$ by faithfulness and additivity. The maps $Q/2Z\to2Z$ induced by $\eta_v$ add in $v$ and kill the corresponding $\eta_v(dF)+2Z$ since $\eta_v^2=0$. Identifying $V$ with $S$ by these vectors gives an alternating scalar form on a plane, either zero or nonsingular.

On the cyclic side $|U|=16$, $|\Delta U|=8$. Since $\Delta$ maps $U/\Delta U$ onto $\Delta U/\Delta^2U$ and likewise on successive images, $|\Delta^2U|\ge4$, $|\Delta^3U|\ge2$. In O2c, $\Delta U$ is elementary (differences take values in the elements killed by two for $C_4\times C_2^4$), and $\Delta$ kills the unique square line. The kernel on $U$ has order two, hence is that line and lies in $\Delta U$ and $\Delta^2U$ by nilpotence on the elementary image. Thus $|\Delta^2U|=4$. In O3b the modulo-doubles rank is one, hence $\Delta^2U\le2Y_M$, necessarily equality. Also $\Delta U$ contains $2Y_M$ by its rank, so $2\Delta U\le\Delta^2U$. In both cases $\Delta^2U$ contains $2Y_M$, is elementary and equals $KH/H$. The image of $[F,t^2]$ modulo $H$ is $(2\Delta+\Delta^2)\Delta U=\Delta^3U\ne0$. $\square$

### Theorem 3 (least witness; O2c and O3b are impossible)

**Proof.** Lemma 2 gives $|K_M|\le8$ since $H/J$ is elementary. Thus $|C|\le2$, so $C$ is central, and $[F,D],[J,N],F'\le C$. If $C=1$, $F$ and $H$ are abelian and $[H,K]=1$ since $[K,D]\le C$. Then $[H,A]=1$ by Lemma 2, contrary to transport of $[F,B]\ne1$.

Hence $|C|=2$, $|K_M|=8$, $K_M/J$ is the moving image line and $J/C$ is central of order two in $P/C$. If $H'\not\le C$, then $|H'|=|F'|=2$, $J=C\times H'$ is central, and $[H,F]=1$ since $[H,N]\le J$ is central (commutation with a fixed element of $H$ kills $N'$). Therefore $[H,A]\le H'$ while $[F,B]$ contains $F'=C$ and a value outside $H$, impossible.

Now suppose $H'\le C$. Work modulo $C$. Then $X=HF$ is abelian, $J$ is central elementary, and $[H,t^2]=1$. Conjugate $[a,d]\in J$ for $a\in H,d\in D$ by any $m_v$. The second argument changes by a factor of $X$ and $a^{m_v}\in H$ commutes with $X$, so $[a^{m_v},d]=[a,d]$. Since the $[a,m_v]$ span $K_M$ modulo $J$, $[K_M,D]=1$ here. For $h$ generating $K_M/J$, the map $v\mapsto[h,m_v]$ into $J$ is therefore additive. Each $g_v$ inverts a commutator $[a,g_v]$ in $hJ$ by Lemma 2, and $t^2$ centralizes $H$. Hence $[h,m_v]=h^{-2}$ on all three directions. Additivity forces the common value to vanish.

Back upstairs $[K_M,M]\le C$, so $|[K,N]|\le2$. Its projection modulo $H$ contains $\Delta^3U\ne0$, so $[K,D]\le [K,N]\cap C=1$. Again $[H,A]\le H'$ by $A\le HK$, whereas $[F,B]$ contains $F'$ and an element outside $H$ (and $F'\le C$). This contradicts equal orders. $\square$

## 3. The nonabelian cases of O5-3

### Lemma 4 (every witness; automorphism bound, GAP-assisted)

If $H$ is nonabelian of order 16 with $d(H)\ge3$, then $H=C_2\times D_8$ or $C_2\times Q_8$, and for the conjugation image $B_H$ of $M$ on $H$,
$$
|B_H|=32,\qquad Z(H)\le[H,M],\qquad |Z(H)|=4.
$$

**Proof.** $B_H'=\operatorname{Inn}(H)$ since $M'=H$. A Sylow 2-subgroup of $\operatorname{Aut}(H)$ contains a conjugate of $B_H$. The test `aut.g` runs over one representative of every conjugacy class of subgroups of that Sylow group. Inner automorphisms form a normal subgroup of the entire automorphism group, and the centre is characteristic; all tests are invariant. Here are the class counts, with pairs $(|B_H|,|[H,B_H]|)$ for those with precisely the required derived image:

|SmallGroups ID at 16|Sylow order|classes|passing pairs|
|---|---:|---:|---|
|11|64|99|$(32,8),(32,4)$|
|12|64|99|$(32,8),(32,4)$|
|13|16|27|none|

The test checks the inclusion of the centre, not only the sizes. These are the three nonabelian possibilities from the r12 size table. $\square$

### Lemma 5 (least witness; transvection test)

If $H/J$ is elementary of order four then $[H,M]\le J$.

**Proof.** In $P/F$ identify $H/J$ with $Q$. If the action on $Q$ is nontrivial, it has order two, with fixed line $Q_1$. On either acting direction $\eta_vZ$ is in $Q$ and killed by $1+v$ since $v^2=1$, hence lies in $Q_1$. The two acting directions generate $V$, giving the same containment for their sum. Thus modulo the preimage of $Q_1$ in $H$ times $F$, $[D,M]=1$. Each $m_v^2$ lies in $D$, so it is central in the image of $M$ there. To check the action on the **full** plane, work instead just modulo $F$: $[D,M]F/F\le Q_1$ is central elementary in the image of $M$. Here $m_v^2$ is zero or $-4tF-2\eta_v(tF)$ in additive notation by squaring $g_v t^{-2\epsilon_v}$. Its differences vanish since $2\eta_w(tF)=-\eta_w^2(tF)\in Q_1$ and $\eta_w\eta_v(tF)\in Q_1$. Thus $m_v^2$ centralizes $M$ modulo $F$. A commutator of two independent acting lifts must project outside $Q_1$, since together with $[D,M]$ it generates $H$ by normal closure and $Q_1$ is invariant. But $[m_v^2,m_w]=1$ modulo $F$ forces this commutator to be inverted, hence fixed on $Q$, a contradiction. $\square$

### Theorem 6 (least witness; all three nonabelian derived types in O5-3 are impossible)

**Proof.** By Lemma 4 only IDs 11 and 12 remain. Both have $H'=\Phi(H)$ a central line of $P$, and likewise for $F$. If $|J|=2$ both lines equal $J$, and $F'\le C_v'\le D'\le J$ gives descent by second derived groups.

If $|J|=4$, $H/J$ is elementary, so $J=Z(H)=[H,M]$ by Lemmas 4–5. Also $|[F,N]|=4$ and $Z(F)=[F,N]$ by transport. If $H'\ne F'$, they generate $J$ centrally, so $[H,M]$ is central and $H$ abelian, impossible. Thus $H'=F'=O$, say. Then $[J,P]\le O$ ($J/O$ is a normal line), so $[H,X]\le O$. Also $[F,D]\le [F,N]\cap J$; this is contained in $O$ unless $[F,N]=J$, in which case $[F,X]\le O$ since $[F,P]\le J$. Hence in all cases $[F,X]\le O$. Now $C_v\le X_0\langle[t,m_v]\rangle$, since $[D,m_v]\le H$ and $C_v/F=\eta_vY$. Modulo $O$ this upper bound is abelian, as $X_0$ is central in $X$ there. Thus $C_v'=O$ for every $v$, again giving descent.

If $|J|=8$, $[H,M]\le J$ by normality of the line $H/J$. Thus $Z(H)\le J$. The scalar commutator form on $M/A$ with values in $H/J$ factors through $B_H/\Phi(B_H)$: the map $M\to B_H$ sends $H$ onto $\operatorname{Inn}(H)$ with kernel on $H$ precisely $Z(H)\le J$, and $H/J$ is central elementary in $M/J$. But $|B_H/B_H'|=8$, so this form has rank at most two. On the other hand $Q$ is a line and projects onto $S\ne0$, so the mixed pairing $D\times V\to H/J$ is precisely $\delta_v$ on $E$ with values in that line. It is faithful in $v$, hence has rank two, while $D$ is isotropic. Choosing two elements of $D$ with independent rows against two basis lifts gives a nonsingular four-by-four alternating block, impossible. The case $J=1$ or $H=F$ is excluded by earlier results. $\square$

## 4. Joint treatment of O4 and O3a

The next argument lifts the fixed-norm calculation from r10 by one layer. We keep the possible extra square $d^2$ in O3a; we do **not** identify the even subgroups of its overgroups with the r11 rank-five hyperplanes.

### Lemma 7 (least witness; initial plane data)

In both cases there is a $d\in D$ such that
$$
\begin{gathered}
D=\langle d,H,F\rangle,\quad D/X_0=C_4,\quad
Z=C_4\times C_2^2,\quad X\le X_*:=X_0\langle d^2\rangle,\\
|J|=8,\quad H/J\simeq S,\quad [H,P]\le J,\quad K_M\le J,\quad
h_v=[d,m_v]J: V\xrightarrow{\sim}H/J,\\
T:=A\cap F=JK,\quad |T:J|=2,\quad |K:C|=2,\quad
f:=[d,t]\text{ generates }F/T,\quad D/A=\langle dA,fA\rangle .
\end{gathered}
$$
Some $C_v\le X_0$. In O4 also $X=X_0$, $F/J$ is elementary and $d^2\equiv t^4\bmod J$. In O3a, $d^4,t^4\in F$ and $d^4\in J$.

**Proof.** In O4 use r9 Proposition 17 with r10 Lemma 1 (the exponent correction). This gives $U=C_8\times C_2$, $Z$ as stated, and $Q$ identified with the fixed plane $S$ by projection. For clarity we give the fixed-norm step of r10 Theorem 8(A) with no order restriction on $F$. There is an involution outside $M$: otherwise all involutions of $N$ lie in $D$, and by counts the same is true of $M$, contrary to an exterior involution. Squaring such an involution $u t^2$, $u\in M$, yields $t^4H=-(1+\tau^2)(uH)\in2Y_M$, since $\Delta$ modulo doubles has nilpotent rank one. Here $tF$ has order eight (else $Y$ splits as $C_4\oplus Z$) and $t^4F$ is outside $Q$ by injectivity of $\pi|_Q$. Every order-four subgroup of $U$ contains $4Y_M$, so $t^4H$ generates $2Y_M$, and $\tau$ fixes this group. Therefore $\Delta Y_M\le U[2]$, forcing equality with $\Delta U=U[2]$. Thus $X=X_0$. Choose $d$ with $2(dH)=t^4H$ since $2U=2Y_M$ by the order-eight generator of $U$. Then $D/X_0$ is cyclic of order four generated by $dX_0$, and $d^2F=t^4F$ since both are the unique nonzero double in $Z$ (indeed $2Z\le 2Y\cap Z$ of order two). This gives the congruence. On $U=\langle dH\rangle\oplus\langle e_0\rangle$ the difference on $e_0$ must be the nonzero element of $4Y_M$ to give the full plane image, and $\Delta(dH)$ complements it. Thus $\Delta^2U=4Y_M$.

In O3a use $Q\cong S=\pi(Z[2])$ with $Q\cap2Z=0$, and $X/F\le Z[2]$ as in Lemma 2. Hence $Z/Q$ is cyclic of order four; take any generator lift $d$. Then $U=\langle dH\rangle\oplus\Delta U$ by exponent four. We have $\Delta^2 U\le2Y_M$ by rank one, and $(\Delta U)\cap 2Y_M$ is a line. If $\Delta U$ is cyclic its doubles give that line. Otherwise $\Delta Y_M\le\Delta U+2Y_M$ by the rank equalities, so $\Delta$ kills $2Y_M$; this is the entire kernel on $U$ by order. Thus $\Delta^2U$ is that line in the elementary case. In both cases $\Delta(dH)$ generates $\Delta U$ modulo the line by the direct sum decomposition.

In both cases $TH/H=\Delta U\cap 2Y_M=KH/H$ by Lemma 1. Since $J\le T$ this proves the assertions about $T,K,f$; $dA,fA$ span $D/A$ by the descriptions of $U$ and $2Y_M$. The $\eta_v$ kill $Q$ since $S$ is fixed, $\eta_vZ\le Q$ and $\pi|_Q$ is injective. Thus $[H,P]\le J$, and $h_v$ projects to $\delta_v(dB)$, giving the stated isomorphism by the plane action. Finally $X/X_0$ has order at most two, so the additive map $v\mapsto[t,m_v]X_0$ has a nonzero kernel direction (in $P/X_0$, $D/X_0$ is central). On that line $C_v\le X_0$. $\square$

### Lemma 8 (least witness; central quotient)

Here $m=2,3,4$ and $T/C$ is central elementary in $P/C$. In O4,
$$
[h,d]\equiv h^2\pmod C\qquad(h\in H).
$$

**Proof.** $K_M\le J$ gives the lower bound on $m$ and $K>1$ the upper. We have $[J,N],[F,D]\le C$, $K/C$ a normal line and $J/C\simeq T/K$ elementary. In $N/K$ the commutators $[H,H],[H,d],[H,t]$ generate $T/K$: $fK$ supplies the single independent direction outside it. Thus those commutators generate $J$ modulo $C$. If $m=2$, $J/C$ is a normal line. If $m=3,4$, then $|C|\le2$, $[J,N],[K,N]\le C$ are central, and commutation with each element of $T$ on $N$ kills $F$. Consequently $F$ is abelian since $F/T$ is cyclic, and $H$ is abelian too. Modulo $C$ the above generators of $J$ are fixed by $M$: $H$ changes by $J$ central in $N$ there, $d,t$ change by factors in $X_*$, and $H$ commutes with $X_*$ there (including $d^2$, since $[H,d]\le J$). Thus $T/C$ is central in all cases.

In O4, modulo $C$, $[X,P]\le T$ central elementary implies $[X,X]=1$ by fixing one entry in the commutator. Also $\exp X\le4$ since $X/J$ is elementary. Hence $[t^4,u]=[t,u]^4[[t,u],t]^6=1$. Therefore $d^2$ is central there. Expanding $[d^2,m_v]$ gives the assertion on the spanning classes $h_v$ and hence on all of $H$. $\square$

### Lemma 9 (least witness; comparison of scalar forms)

The case $m=4$ is impossible. If $m=3$ and $C\le K_M$, identify the plane $H/J$ with $V$ using $h_v$. In the plane $J/C$ choose first axis $K_M/C$. Then the two maps of $H/J$ given by commutation with $d,t$ modulo $C$ have the form
$$
(\alpha,0),\qquad (b,p),
$$
where $\alpha,p$ are independent linear functionals. Moreover $[f,m_v]K_M$ represents $p(v)$ in $J/K_M$, and $F/J$ is elementary.

**Proof.** In both cases considered here $C\le K_M$. The cross pairings in $N$ between $S$ and $dB,tB$ are given by $[H,d],[H,t]$ modulo $C$ under $T/K\simeq J/C$. They span $J/C$ by Lemma 8 since $H$ is abelian. The first map takes values in $K_M/C$, a line. Write the second projection modulo that axis as $p:V\to J/K_M$; this is onto. In $M$ we have $[d,f]\in C$, and conjugating $f=[d,t]$ by $m_v$ gives $[f,m_v]K_M=p(v)$. Indeed modulo $K_M$, $d$ changes by a member of $H$ representing $h_v$, $t$ changes by $w\in X_*$, $[d,w]\in K_M$ since $[d,F]\le C$, and $H$ centralizes $M$ in this quotient. The additional $[h,t]$ belongs to $J$ and commutes with $w$ there.

For a four-space with an isotropic plane, nonsingularity is equivalent to invertibility of the two-by-two cross block: a singular block has a radical vector in the plane; an invertible block forces both components of a radical vector to be zero. In $M/A$ take the isotropic plane $\langle dA,fA\rangle$. For each nonzero scalar on $J/K_M$ the $f$ row is nonzero, and the $d$ row runs over all four functionals as the scalar is extended to $H/K_M$. Thus there are $2(2^{m-2}-1)$ nonsingular forms. On $W$ take $S$, which is isotropic. For $m=4$ the first cross column has one possible nonzero value and the second then runs over all four values since $p$ is onto; the scalar on $fK$ is free. This gives zero or four nonsingular forms, not six. For $m=3$ the columns with first nonzero are $\alpha,b$ or $\alpha,b+p$, again twice each. Exactly two nonsingular forms require $\alpha,p$ independent.

In O3a the vector $fA$ has contraction image a line. In $W$ every vector outside $S$ pairs onto a nonzero vector of $T/K$ against $S$ (by the two displayed columns and independence), and outside $T/K$ against a complementary vector modulo $S$. So $fA$ must be carried into $S$ by transport. The elements of order dividing two in $Y$ project precisely onto $S$, and adding doubles does not affect this property by exponent four. Therefore $fH$ has order two. Since $fH$ generates $\Delta U$ modulo its line in $2Y_M$, $\Delta U$ cannot be cyclic of order four. O4 was already elementary. $\square$

### Lemma 10 (least witness; two central-layer tests)

Put $R_2(B_0)=[R(B_0),B_0]\Phi(R(B_0))$. If $m=2$, or $m=3$ with $C\le K_M$, then $R_2(N),R_2(M)\le C$. Equality of both with $C\ne1$ is impossible. If $m=3$, $C\le K_M$, both therefore vanish. If $m=2$ and $R_2(N)=R_2(M)=1$, then $T$ is central elementary in $P$.

**Proof.** $K,K_M\le T$ and Lemma 8 give the containments. On the line with $C_v\le X_0$, $R(G_v)\le T$ by Lemma 1, since $X_0/T$ is elementary and $[H,N]\le J$. Hence $R_2(G_v)\le C$ there, and the equality case gives monotone descent.

For the last assertion $K_M=J$. Thus $J,K$ are elementary and central in $M,N$ respectively, and $C$ is central in $P$. The group $H$ is abelian since $[H,M]\le J$ is central in $M$; likewise $F$ is abelian. First $F/J$ is elementary. Only O3a needs proof. The two independent scalar forms of $M$ into $H/J$ have common radical exactly $\langle fA\rangle$: a nonzero $V$-coordinate pairs with $d$, and a nonzero $d$-coordinate in $D/A$ pairs with the lifts. In $N$ projection to $F/T$ has radical $S$, so the common radical is in $S$. The same short-vector argument as in Lemma 9 proves the assertion. This argument in fact uses only $m=2$, not vanishing of $R_2$.

We now have $[d^2,t]=f^2[f,d]\in C$ and $[d^2,X_*]=1$ since $[H,d]\le J$ is central elementary in $M$ and $[F,d]\le C$. Thus $[d^2,u]\in J$ for $u\in M$ is fixed by $t$: $d^2$ changes by a central factor, $u$ by a factor of $X_*$ centralizing $d^2,J$. Writing $h=[d,u]$, this commutator is $h^2[h,d]$, and $h^2$ is fixed by $t$ since $h$ changes by $J$. Therefore $[H,d]$ is fixed by $t$, using generation modulo $J$. Conjugating $[h,d]$ by $t$ now yields $[h,f]=1$ for $h\in H$ since $J$ is central in $M$. As $T=JK$ centralizes $H$, this gives $[H,X_*]=1$. Conjugating $[H,M]$ by $t$ similarly fixes it pointwise, so $J=K_M$ is central in $P$. Finally $F$ commutes with $X_*$, and $M$ changes $F$ by central involutions in $J$ and $N$ by $X_*$, so fixes $[F,N]$ and $\Phi(F)$. Thus $T=JK$ is central elementary. $\square$

### Lemma 11 (least witness; $m=2$)

The case $m=2$ is impossible.

**Proof.** Here $|J|=|K|=8$, $|C|=4$. By Lemma 10 the two $R_2$ groups have order at most two. They cannot be distinct lines, as follows. If distinct they generate $C$ centrally and elementarily. Then $[J,N],[K,N]\le C$ are central so $T$ centralizes $F$, making $F$ and $H$ abelian. By the common radical argument of Lemma 10, $F/J$ is elementary. Thus $f^2\in C$ and $e=[f,t]$ generates $K/C$ because $\Delta^2U$ generates $TH/H$. Hence $e^2=[f^2,t]=1$ since $F$ is abelian. This makes $K$ and by transport $J$ elementary.

Now $[J,M]=R_2(M)$ is nontrivial and $C$ is central of index two in $J$. Let $\chi$ be the character of $M$ with kernel $C_M(J)$. We must have $[H,M]\not\le C$, else $M$ fixes all squares of $H$ and centralizes $[H,M]$, and hence centralizes $K_M=J$. For each $h\in H$ write $a_h(u)=[h,u]C\in J/C$. Since $H$ is abelian and $M/H$ abelian the conjugation operators of $M$ commute on $H$. Thus $a_h(u)\chi(w)=a_h(w)\chi(u)$, by comparing the commutators of $[h,u]$ with $w$ and of $[h,w]$ with $u$. For some $h$ this says $a_h=\chi\ne0$. Therefore whenever $\chi(u)=1$, $[h,u^2]=[[h,u],u]\ne1$ since $J$ is elementary.

But every $m_v^2$ centralizes $H$: $t^2$ changes $H$ by central factors in $C$ and fixes $J$ since $[J,t]\le C$, so on $H$ its action has order dividing two and commutes with $g_v$ (which changes $H$ by $J$ and fixes $C$). Thus $\chi(m_v)=0$. Also $\chi(X_0)=0$ since $H,F$ are abelian. Consequently $\chi(d)=1$, and $C_M(J)$ is generated by $X_0,d^2,m_x,m_y$ for two independent lines. Its derived subgroup lies in $J$: this is clear for the first two generators against the others by centrality and exponent two of $H/J$ in $M/J$. For the last pair $m_xm_y$ differs from $m_{x+y}$ by $X_0\langle d^2\rangle$. Modulo $J$ that factor is central (also $[F,M]\le J$), with square in $F$ since $d^4\in F$. Each $m_v^2$ lies in $\langle t^4,F\rangle$ by squaring $g_vt^{-2\epsilon_v}$ in $P/F$ and using $\exp(X_*/F)=2$. Thus $[m_x,m_y]\in H\cap\langle t^4,F\rangle=J$; in O4 this uses $t^4F\notin Q$ and $|t^4F|=2$.

Transport gives $C_N(K)'\le K$. Yet $[K,D]\le C$ and in fact $[K,D]=1$: $K=\langle C,e\rangle$, $[f,D]\le C$ is central and $F$ is abelian, so $[f,t]$ commutes with $D$ by conjugating $[f,D]$ by $t$. Thus $D\le C_N(K)$ whereas $[H,d]\not\le C$ by $a_h(d)=1$. This contradiction rules out distinct lines.

If instead the two $R_2$ groups coincide with a line $O$, work modulo $O$. Now $J,K$ are elementary central in their respective kernels, $C$ is central modulo $O$, and $F/J$ is elementary by the radical argument of Lemma 10 **upstairs**. The last paragraph of Lemma 10 applies verbatim in this quotient: $H,F$ are abelian there because $[H,M]\le J$, $[F,N]\le K$, and the central-square computation gives $T/O$ central elementary. Hence $R_2(G_v)\le O$ on the line with $C_v\le X_0$, yielding descent.

We are left with $R_2=1$ on the kernels and $T$ central elementary by Lemma 10. It has index two in $F$. Thus $\Omega_1(Z(M)\cap H)$ has index two in $H$ (proper by $K_M\ne1$) and contains $J$. Write the corresponding functional as $l$ on $H/J$. Then for $h\in H,u\in M$ we have
$$
h^2=l(hJ)s,\qquad [h,u]=l(hJ)b(u)
$$
additively in $J$, with $b$ additive and $s\in J$. For the two independent directions with $l(h_v)=1$, inversion of $[d,g_v]$ gives $b(m_v)=s$: the commutator differs from $[d,m_v]$ by central elements of $T$ since $[d,t^2]\in K$ and $t^2$ centralizes $H$. Since $[H,X_0]=1$, $K_M$ is generated by $s,b(d)$ and has order at most four, a contradiction. $\square$

### Lemma 12 (least witness; $m=3$ and $C\not\le K_M$)

This case is impossible.

**Proof.** $C$ is a central line, $J=C\times K_M$, and $[J,M]\le C\cap K_M=1$ by Lemma 8. Also $\Phi(J)\le C\cap K_M=1$, and $[H,F]\le C\cap K_M=1$. Thus $[H,X_*]=1$ (use $[H,d]\le K_M$ central elementary in $M$). Conjugating $[H,M]$ by $t$ fixes its values: $H$ changes by $J$ central in $M$, $M$ by factors of $X_*$ centralizing $H$. Likewise $t$ fixes $\Phi(H)$ since $J$ is elementary and $H$ abelian. Thus $K_M$ and $J$ are central in $P$. By transport $K$ is elementary central in $N$ and in fact in $P$, because $[F,X_*]=1$ ($[F,d]\le C$), $[F,M]\le J$ and $M$ changes $N$ by $X_*$. This proves central elementary structure of $T$.

Use the last paragraph of Lemma 11: $K_M=\langle s,a\rangle$ where $a=b(d)$ and $s$ are now necessarily independent since $|K_M|=4$. This already excludes O4 by Lemma 8, since $a=s$ modulo $C$ and both belong to $K_M$.

In O3a, $H^2=\langle s\rangle$ and $F^2=\langle f^2\rangle$ are lines because $T$ has index two in $F$ and is elementary. Consider the intrinsic scalar form obtained by squaring commutators. This is a scalar form in our spaces since the derived groups are abelian and $K,K_M$ are elementary. Its radical on $W$ is exactly $S$: $H$ has commutators in $J$ against $N$ and $[d,t]=f$ squares nontrivially. On $M/A$ the radical contains $fA$ since $[F,M]\le J$. Thus $fH$ has order two by the short-vector argument of Lemma 9, so $F/J$ is elementary and $F^2=C$.

On $M$ the action on $H$ has order four because $a,s$ are independent and $b(m_v)=s$ on two independent directions. On $N$ only the action on $f$ is needed since $T$ is central. It follows that $[f,d]$ generates $C$: otherwise $D$ centralizes $F$ and the action is generated by $t$ of action order at most two since $K$ is central elementary. Thus $[f,d]=f^2$. In particular $d^2$ centralizes $N$ by $[d^2,t]=f^2[f,d]=1$ and $[d^2,X_*]=1$. Hence $|Z(N)|\ge 2|T|=32$.

But $Z(M)\le A$: the two scalar forms through $H/J$ have common radical $\langle fA\rangle$, and $[f,d]$ is outside $K_M$. Now $A=\langle H,T,d^2\rangle$, since $2Y_M$ is spanned by $d^2H$ and $TH/H$ by the direct decomposition of $U$. Modulo $T$ write a central element as $h d^{2i}$ with $i=0,1$ (since $d^4\in J$). Commuting with $d$ forces $l(hJ)=0$ since $a\ne0$. Then commuting with a lift $m_v$ with $l(h_v)=1$ forces $i=0$ since
$$
[d^2,m_v]=l(h_v)(s+a)
$$
in additive notation. This bounds $|Z(M)|\le 2|T|$, so equality is necessary and $Z(N)=\langle T,d^2\rangle$. But $C_P(N)=Z(N)$ by faithfulness on $E$, so $Z(G_v)=Z(N)^{m_v}$. The displayed formula and centrality of $T$ give orders $32,16,16$ in some order, impossible. $\square$

### Lemma 13 (least witness; $m=3$, $C\le K_M$, squares)

O4 is impossible. In O3a either $F,H$ are elementary or their square lines are distinct and the square functional on $H/J$ equals $p$.

**Proof.** By Lemmas 8–10, $F,H$ are abelian, $F/J$ is elementary, $K_M,K$ are elementary central in $M,N$, respectively, and $\alpha,p$ are independent. In particular $F^2\le C$. Suppose $F^2=C$. If $H^2=C$, then $\Phi(X_0)=C$ since $[F,H]\le C$. Descent follows from $F\le C_v$ on all lines and $C_v\le X_0$ on one. Otherwise $H^2$ is another central line, necessarily in $K_M$, and $J$ is elementary since its squares lie in both lines. Hence $T=JK$ is elementary. The scalar form of squared commutators on $N$ has radical $S$ as in Lemma 12, a plane isotropic for **all** scalar forms. On $H/J$ let $s$ be the nonzero functional induced by squaring, viewed on $V$ by $h_v$. The squared form on $M$ has $fA$ in its radical and pairs $dA$ with the lifts by $s$. For $v_0$ generating $\ker s$, a further radical vector is $m_{v_0}d^iA$ for a suitable $i$: it already pairs trivially with $d,f,m_{v_0}$ and one can cancel the pairing with a complementary lift by adding $dA$. Isotropy for all forms now gives $p(v_0)=0$ by Lemma 9, so $p=s$.

For O4, Lemma 8 gives $\alpha=s$, a contradiction. In O3a we will derive a contradiction in Lemma 14 also for this non-elementary alternative; thus for the moment retain it with $s=p$. If instead $F^2=1$, the same holds for $H$ and O4 is already impossible by $\alpha\ne0$ and Lemma 8. $\square$

### Lemma 14 (least witness; $m=3$, $C\le K_M$, O3a)

Both square alternatives from Lemma 13 are impossible.

**Proof.** Use $S=H/J$ with the stated coordinates. The action of $N$ on $F$ factors through $W$, since $[F,N]\le K$ is central elementary in $N$, and likewise for $M$ on $H$. Write $\beta_N,\beta_M$ for the pairings of Lemma 1.

First $[J,d]=1$. Suppose otherwise. Since $C\le K_M$ and $K_M$ centralizes $M$, the nonzero map $j\mapsto[j,d]$ identifies $J/K_M$ with $C$. For $u=m_v$ write $f^u=fj$ with $j\in J$, $d^u=dh$ with $hJ=h_v$. Conjugate $[f,d]\in C$ by $u$. Since $F,H$ are abelian and $[J,d],[f,h]\le C$ central, we get $[f,h]=[j,d]^{-1}$. By Lemma 9 this says $[f,h]$ is precisely $p(v)$ in the coordinates of $C$. In particular $[H,f]=C$.

For a kernel $Y_0$ write $O(Y_0)$ for the inverse image of the elements killed by two in its abelianization. Here $O(N)/B=S$, $O(M)$ contains $f$, and $[F,O(N)]\le C$: the latter subgroup $O(N)$ is generated by $H,B$, and $B$ centralizes $F$. Thus an isomorphism $M\to N$ necessarily carries the line $[H,O(M)]\supseteq C$ onto $[F,O(N)]=C$. It therefore takes
$$
\{u\in M:[H,u]\le C\}\quad\text{onto}\quad
\{u\in N:[F,u]\le C\}=D\langle t^2\rangle .
$$
For the equality, $[F,D]\le C$ while $[f,t]\notin C$ since $\Delta^2U$ is the nonzero line in Lemma 7. The first subgroup contains $f$ and projects onto $V$: it has index two and does not contain $d$ since $\alpha\ne0$.

Under this isomorphism $fA$ maps into $S$ by the contraction test of Lemma 9; write its image as $hB$ with $h\in H$. As $[H,f]=C$, the element $h$ acts nontrivially on $F$ (changing representatives by $B$ has no effect). Hence $p(hJ)=1$ since $F=\langle f,J,K\rangle$, $J$ is in $H$ and $K$ centralizes $N$. But $\beta_N(hB,-)$ has rank one, forcing $\alpha(hJ)=0$ by the columns $(\alpha,0),(b,p)$. Thus $hB$ is radical on $E$ for $\beta_N$. This is impossible: $fA$ is not radical on the corresponding subgroup in $M$, since it projects onto $V$ and pairing with $f$ there yields the nonzero $p$. This proves $[J,d]=1$.

The same conjugation identity now gives $[H,f]=1$ and hence $[H,F]=1$. Since $K_M$ centralizes $M$ and is elementary, $[H,d^2]=1$, thus $[H,X_*]=1$. In the non-elementary alternative $K_M=C H^2$ is central in $P$. In the elementary alternative $K_M$ need not a priori centralize $N$. To see that it does, $[d^2,t]=f^2[f,d]\in C$ is central and $[d^2,X_*]=1$. Hence $[d^2,m_v]$ is fixed by $t$ since it lies in $K_M$ and commutes with $X_*$. It equals $[[d,m_v],d]$ in this elementary alternative; by $\alpha\ne0$ these values generate $K_M$ together with $C$. Thus in both alternatives $K_M$ is central in $P$.

Consequently $M$ fixes $[H,t]$ pointwise: it changes $H$ by central factors of $K_M$, and $t$ by $X_*$ centralizing $H$. Since $[H,t]K_M=J$ by $p\ne0$, $J$ centralizes $M$.

Suppose $[J,t]\ne1$, necessarily $[J,t]=C$. Write $e=[f,t]$ generating $K/C$. The centralizer of $N$ in $F$ is exactly $K_M K$: it contains that group of order eight, no element outside $T$ centralizes $t$ by projection modulo $C$, and $J$ is not fixed. We have
$$
Z(N)=\langle K_M,e,d^2j_0\rangle
$$
for some $j_0\in J$. Indeed the common radical on $W$ is zero: outside $S$ use Lemma 9, and on $S$ use independence of $\alpha,p$. Hence $Z(N)\le B=\langle F,d^2,t^2\rangle$. A nonzero $t^2$ coordinate modulo $F$ is impossible by commutation with $d$, since $[d,t^2]=f^2 e\notin C$ but $[F,d]\le C$. Since $[d^2,t]\in C$, choose $j_0$ cancelling it, and $[d^2,D]=[j_0,D]=1$ as already proved.

Conjugating $e=[f,t]$ by $m_v$ gives $[e,m_v]=[j,t]$ with $j=[f,m_v]\in J$, as $[t,m_v]\in X_*$ centralizes $F$. Thus this is the value $p(v)$ in $C$. Also $[d^2j_0,m_v]=[d,m_v]^2[[d,m_v],d]$ has coordinate $\alpha(v)+s(v)$ in $K_M/C$, with $s=0$ in the elementary case and $s=p$ otherwise. Since $\alpha+s,p$ are independent, there is a line where both are one, giving image of order four on $Z(N)$, and another with $p(v)=0$, giving order at most two. This contradicts $Z(G_v)=Z(N)^{m_v}$.

Hence $J$ is central in $P$, and $T=JK$ is elementary central in $N$ (for the non-elementary alternative $J^2\le H^2\cap F^2=1$). By transport $\Omega_1(C_H(M))$ contains $J$ and has index at most two in $H$; if it is all of $H$, $\alpha=0$. Otherwise commutation with $d$ modulo $C$ and squaring on $H$ both vanish on this hyperplane, so the non-elementary possibility $s=p$ contradicts independence of $\alpha,p$. In the elementary case $K$ is central in $P$ too, since $[F,X_*]=1$ and $M$ changes $F$ by central elements of $J$. The index-two argument at the end of Lemma 11 with zero square functional gives $|K_M|\le2$, impossible. $\square$

### Theorem 15 (least witness; O3 and O4 are impossible)

**Proof.** Theorem 3 disposes of O3b. For O3a and O4, Lemmas 7–9 leave only $m=2,3$, excluded by Lemmas 10–14. $\square$

## 5. O1: derived group of order 64

### Lemma 16 (least witness; O1p inputs and tensor)

Here $X=X_0$, $|J|=16$, $H/J,F/J$ are elementary planes, $[H,P],K_M\le J$, and $D=\langle d,X\rangle$ with $dX$ of order two. With $f=[d,t]$, $h_v=[d,m_v]J$, $T=A\cap F$, we have $T=JK$, $|K:C|=2$, $d^2\in T$, $f$ generates $F/T$, $e=[f,t]$ generates $K/C$, $D/A=\langle dA,fA\rangle$, and $v\mapsto h_v$ identifies $V$ with $H/J$. Moreover
$$
T/C\text{ central elementary in }P/C,\quad
H'\le C,\quad \Phi(F)\le C,\quad \Phi(H)\not\le C,\quad
h^2\equiv[h,d]\pmod C\quad(h\in H).
$$
For $r=2$, if $O\trianglelefteq P$, $O\le J$ and $T/O$ is central elementary in $P/O$, then $K_M\le O\Phi(H)$.

**Proof.** We give the plane calculation of r9 Lemmas 7, 8 and 13 with the present orders. Here $|F|=64$ but $|Y|=32$, $\dim W=4$, $\dim E=3$, $\dim S=2$. By §1, $X/F=L=S=Q$ and $[H,P]\le J$ since $S$ is fixed. Thus $|H:J|=|F:J|=4$, $|J|=16$, $K_M\le J$ and $2\le m\le5$. On $Y_M=C_4\times C_2^3$ the difference $\Delta$ kills the unique double line and has elementary image. Now $|U|=8$ and $\Delta U=X_0/H$ is a plane. Its restriction to this plane is nilpotent (a power of two of the difference is zero there since $\tau$ has 2-power order). The kernel on $U$ has order two, contains $2Y_M$, and meets the plane nontrivially. Thus $\Delta^2U=2Y_M\le\Delta U$. By Lemma 1 this gives $A=HK$, $T=JK$, $|K:C|=2$, and $|C|=2^{5-m}$.

Take $d$ outside $X$ in $D$. Then $d^2\in A\cap F=T$, $f=[d,t]$ generates $F/T$ (apply $\Delta$ on $U/\Delta U$), and $e=[f,t]$ generates $K/C$ (apply $\Delta$ again). Therefore $D/A$ has basis $dA,fA$. Since $E/S$ is generated by $dB$, faithfulness and additivity give the isomorphism $v\mapsto h_v$.

Work modulo $C$, suppressing bars. We have $[J,N]=[F,D]=\Phi(F)=1$ by their original containment in $J\cap K$, and $K$ is a central line. As $H/J$ is a plane and $J$ centralizes $H$, $H'$ is generated by one commutator of order at most two, hence central in $P$. In $N/K$ the values from $[H,H],[H,d],[H,t]$ span $JK/K$: $N$ is generated by $H,d,t,F$ and $f$ supplies exactly one remaining direction. Thus they generate $J$ in this calculation quotient ($J\cap K=1$ here). Conjugating by $M$ changes $H$ by factors in $J$ and $d,t$ by factors in $HF$; modulo $H'$ this fixes all these commutators since $J$ centralizes $N$ and $F$ centralizes $D$. Hence $[T,M]\le H'$.

For $\widehat h_v=[d,m_v]$ we get $[d^2,m_v]=\widehat h_v^2[\widehat h_v,d]\in H'$. Both the left side and the square are fixed by $M$, the latter because the change is by $J$ elementary and central in $H$. Yet conjugation of $[\widehat h_v,d]$ by $m_w$ multiplies it by $[\widehat h_v,\widehat h_w]$, since $J$ centralizes $N$. Thus $H'=1$ here by spanning, $T$ is central elementary, and $h^2=[h,d]$ for all $h\in H$ by linearity on $H/J$. Returning upstairs gives the congruence and $H'\le C$.

For the tensor, work modulo $O\Phi(H)$. Then $[X,P]$ is central elementary, so $X$ is abelian. The square identity on $d^2\in T$ gives $[H,d]=1$ by spanning, and $[f,d]=f^{-2}$. Choose basis lifts $x,y\in M$ adjusted by $d$ so $[t,x],[t,y]\in HT$ (use the central line $X/HT$ modulo $HT$). With $x_v=x,y,xy$ write $g_v\equiv x_vd^{\kappa_v}$ modulo $X\langle t^2\rangle$. Then $b_v(hJ)=[h,x_v]$ and $p_v=[f,x_v]$ add in $v$. The inverted $[d,g_v]$ represents $h_v$ modulo $T$ and has square one here, giving $b_v(h_v)=0$. Write $[t,g_v]=h f^{\kappa_v}z$, $z\in T$. Rank two makes $hJ$ independent of $h_v$, by projection to $W$. Inversion gives $b_v(hJ)=\kappa_v p_v$ additively, since $[f,g_v]=p_v f^{-2\kappa_v}$ multiplicatively. Hence $b_v$ is the functional killing $h_v$ times $\kappa_v p_v$. Additivity of $b_v$ forces these three coefficients to coincide, and additivity of $p_v$ forces the common value zero. Thus $K_M\le O\Phi(H)$.

Suppose $\Phi(H)\le C$. Rank two then contradicts the tensor with $O=C$ since $|K_M|=2|C|$. At rank one, $[H,d]\le C$ by the congruence and $[F,D]\le C$, so $D'\le C$. Thus $\beta(E,E)=0$ and $m\le3$ since the three values against $tB$ span. If $m=2$, then $J/C$ is a line, spanned by $[H,t]$ modulo $C$. On exactly one of the three nonzero $h_v$ this map vanishes. Since $I_v=\langle h_v\rangle$ and its square and all its pairings against $E$ vanish modulo $K$, (1) gives $R(G_v)=K$ on just that direction, impossible.

For $m=3$ the map $(v,w)\mapsto[\widehat h_v,m_w]C$ is bilinear into $J/C$ since $[H,D]\le C$ and $J/C$ is central. Its diagonal vanishes: modulo $C$, $[d,g_v]$ differs from $\widehat h_v$ by a factor in the central elementary $T/C$ since $[d,t^2]\in K$, and $t^2$ centralizes $H$ there. Inversion and elementarity of $H/C$ give the claim. The image spans at most one dimension (an alternating pairing on a plane), so $|K_MC:C|\le2$. This forces $C\le K_M$ by orders.

Transport of $\beta(E,E)=0$ gives a common isotropic hyperplane $Y_*$ in $M/A$ for the full pairing. The projected pairing into $H/J$ has common radical precisely $\langle fA\rangle$: a nonzero exterior coordinate pairs with $d$ and a nonzero $d$-coordinate in $D/A$ pairs with the lifts. Each nonzero scalar projection has rank two because it kills $fA$ on a four-space, so its isotropic hyperplane contains its radical by projection to the nondegenerate plane. Thus $fA\in Y_*$. But $dA\notin Y_*$ since its joint orthogonal space modulo $J$ is just the two-space $D/A$. Hence $Y_*$ maps onto $V$, and $D'\le C\le K_M$ gives $[f,M]\le K_M$. Modulo $K$, conjugating $[d,t]$ by $m_v$ gives $[f,m_v]K=[\widehat h_v,t]K$ since $[t,m_v]\in X\le D$ and $D'\le K$. These values span $JK/K$ of dimension $m-1=2$, whereas $K_MK/K$ has dimension one. This contradiction finishes the proof. $\square$

### Lemma 17 (least witness; O1p, $m\ge3$)

These cases are impossible.

**Proof.** Here $|C|=2^{5-m}$ and $1<|\Phi(H)|=|\Phi(F)|\le |C|$, so $m\le4$. Write $a:H/J\to J/C$ for $h\mapsto h^2C=[h,d]C$, a nonzero linear map, and $b_0$ for $h\mapsto[h,t]C$. Together they span by Lemma 16. The image of $a$ is a line. Indeed otherwise $m=3$, $\Phi(H)$ has order four and is disjoint from $C$, and $J=C\times\Phi(H)$. Thus $\Phi(H)$ is central elementary in $P$ by centrality modulo $C$, and $H'\le C\cap\Phi(H)=1$. The subgroup $C=\Phi(F)$ is elementary central in $N$ by transport. Thus $J$ is elementary, $e^2=[f^2,t]=1$, and $F=\langle f,e,J\rangle$ is abelian with square subgroup at most a line, impossible.

Rank one for the module is impossible: in that case $R(G_v)/K$ has dimension the rank of the pair $a(h_v), b_0(h_v)$ by (1) (the square equals the first value). On $\ker a$ this is at most one, forcing both other $b_0$ values into $\operatorname{im}a$, contradicting spanning. Thus $r=2$ and $K_M=C\Phi(H)$ by the tensor and orders. Write $\alpha$ for the scalar coordinate of $a$ and $p=b_0\bmod K_M$, onto the $(m-2)$-space $J/K_M$. In $M/A$ the plane $\langle dA,fA\rangle$ is isotropic since $[d,f]\in C$, and $[f,m_v]K_M=p(v)$: conjugate $[d,t]$ modulo $K_M$; $[t,m_v]\in HF$ and $[d,HF]\le K_M$, $[H,HF]\le K_M$, $[H,t]\le J$ central modulo $C$. In $W$ the plane $S$ is isotropic by $H'\le C$. Both ambient dimensions are four. Count invertible cross blocks as in Lemma 9. On $M$, any nonzero scalar on $J/K_M$ gives a nonzero $f$ row by surjectivity of $p$; its four extensions have the four possible $d$ rows by $v\mapsto h_v$. Thus $2(2^{m-2}-1)$ forms have rank four. On $N$ the first column must be $\alpha$, and the second ranges over $b+\lambda p$, with $b$ a fixed first coordinate of $b_0$, $\lambda\in(J/K_M)^*$; there are two free choices on $fK$. For $m=4$ the second column takes all four values, giving four nonsingular forms instead of six. For $m=3$ exactly one of $b,b+p$ must be independent of $\alpha$ to give two forms; this requires $p,\alpha$ independent.

Put $A_0=C\cap\Phi(H)$. If $\Phi(H)$ has order two then $A_0=1$, $H,F$ are abelian and $J$ is elementary. Since $f^2\in\Phi(F)$ is central we have $e^2=1$. Squaring commutators gives intrinsic scalar forms: on $N$ the radical is $S$ since $T$ is elementary, and on $M$ the mixed row at $d$ is $\alpha$. Isotropy of this radical for all forms forces $p=\alpha$ exactly as in Lemma 13, impossible.

Otherwise $\Phi(F)=C$ has order four and $A_0$ is a central line. If $C$ is cyclic then $\Phi(C)=\Phi(\Phi(H))=A_0$, and $\Phi(X)\le C\Phi(H)$ by $[H,F]\le C$. The latter product is elementary modulo $A_0$, so $\Phi^2(X)=A_0$. Since every $C_v=X$, this gives descent by the double Frattini of the derived group.

Let $C$ be elementary. It is centralized by $X$ since a 2-subgroup of $\operatorname{GL}_2(2)$ is abelian. Also $[C,P]\le A_0$ and $[\Phi(H),P]\le A_0$, since both have a normal subline $A_0$. Thus $K_M=C\Phi(H)$ is elementary and $[K_M,M]\le A_0$. Transport gives $K$ elementary and $|[K,N]|\le2$, hence $K$ centralizes $F$. If $F$ is nonabelian then $[C,N]\ne1$ (else $[J,N]\le C$ central in $N$ would make $J$ centralize $F$, so $T$ centralizes $F$). Therefore the only $P$-normal line in $C$ is $A_0$. Also $F'\le[K,N]$ since $[F,N]\le K$; hence $F'=A_0$ and $H'=A_0$. Squaring modulo this common derived line is a homomorphism on each derived group, with a line as image and killing $K,K_M$ respectively. Since $J^2\le A_0$ and $K$ is elementary, the same radical argument again gives $\alpha=p$.

Finally if $F,H$ are abelian, $J^2=A_0$: otherwise $T$ is elementary and $F^2$ has order at most two. All scalar forms obtained by squaring commutators on $N$ are singular: $S$ is isotropic and the column against $d$ is zero since $[H,d]\le K_M$ is elementary. But on $M$ the two functionals on $\Phi(H)$ nonzero on $A_0$ yield $f$ row $p$ (squaring identifies $J/K_M$ with $A_0$), while their rows at $d$ differ by $\alpha$. One is therefore nonsingular since $\alpha,p$ are independent. The plane $D/A$ used here is isotropic since $[f,d]\in C$ is killed by squaring. This contradicts transport. $\square$

### Lemma 18 (least witness; O1p, $m=2$)

This case too is impossible.

**Proof.** $K_M=J$, $|C|=8$. Rank one is excluded by the pencil argument of r9 Lemma 9: the mixed rows of the two forms through $H/J$ have common radical $fA$, and the transported common radical lies in $S$ by projection to $F/T$. Thus exactly one $h_v$ is radical, and $h_v^2$ in the pairing quotient equals $[h_v,d]$ by Lemma 16, giving $R(G_v)=K$ on just that line. Hence $r=2$ and $J=C\Phi(H)$.

Put $L_0=[C,P]\Phi(C)$, $A_0=C\cap\Phi(H)$, $W_0=L_0A_0$. We use the following elementary observation: for any proper $P$-normal subgroup $I<C$, $IL_0<C$. Indeed the nonzero dual of $(C/I)/\Phi(C/I)$ has an odd number of nonzero vectors, so admits a nonzero $P$-fixed functional. In particular $W_0<C$ since $|\Phi(H)|\le8$ by $d(H)\ge3$ and $\Phi(H)\not\le C$.

Modulo $L_0$, $C$ is central elementary, $[J,N],[K,N]\le C$, so $T$ centralizes $F$ and $F$ is abelian. Since $e^2=[f^2,t]=1$ there, $\Phi(K)\le L_0$ upstairs. Modulo $W_0$ the subgroup $J$ is central elementary, being generated by $C$ and the normal line coming from $\Phi(H)$. Thus $[H,X]=1$ here, and $X$ is abelian. Hence $M$ fixes $K$ modulo $W_0$ (it changes $F$ by central elements of $J$ and $N$ by $X$). Put $B_0=[K,N]\le C$. We have proved $T/(W_0B_0)$ central elementary, so the tensor of Lemma 16 gives $J\le W_0 B_0\Phi(H)$. Intersecting with $C$ yields $C=W_0 B_0$, hence $C=A_0B_0$ by the fixed-functional observation. Both factors are proper since $|B_0|=|[J,M]|\le |W_0|$. Consequently $[C:L_0]\ge4$ (both factors remain proper modulo $L_0$).

If $C$ is not elementary then $L_0=\Phi(C)$ is a line. Thus $\Phi(K)=\Phi(J)=L_0$ by inclusion and equal orders, and $[J,K]\le L_0$ by the centralization of $F$ modulo $L_0$ above. Hence $\Phi(T)=L_0$ and descent follows by $\Phi(R(-))$ since $K\le R(G_v)\le T$.

If $C$ is elementary, so is $\Phi(H)\simeq\Phi(F)\le C$. The action of $P$ on $C$ has $[C,P]\le L_0$ central of order at most two, hence $X$ centralizes $C$. Thus $J=C\Phi(H)$ is elementary. Modulo $L_0$, $[J,P]\le C$ is central, so $[J,H]\le L_0$ upstairs. As $M$ changes $H$ by factors in $J$, it fixes squares there modulo $L_0$. Hence $[J,M]\le L_0$ by $J=C\Phi(H)$. This is central, so $[J,H]=1$ exactly. Now $M$ fixes $\Phi(H)$ exactly by the same square argument. But $|B_0|=|[J,M]|\le2$, so $B_0$ is central, and $J=\Phi(H)B_0$ forces $[J,M]=1$. This contradicts $C=A_0 B_0$ with $A_0<C$. $\square$

### Lemma 19 (least witness; O1r regular layer)

Here $m=3$ or $4$. There are three distinct maximal subgroups $R_i=R(G_i)$ of $F$ covering $F$, one of which is $J$.

**Proof.** Use the regular basis of §1, $a_i=[t,g_i]$ for all three directions, $h\in H$ lifting the socle, $a=a_1$, $b=a_2$. Here $L=E=Z$ gives $X=D$, and $Q=S$ is a line, so $|J|=32$ and $K_M\le J$. Since $|\Delta U|=2$ with zero rank modulo doubles by Lemma 1, $\Delta U=2Y_M$, giving $A=HF$ and $K\le J$. Also $\Delta Y_M=U$ is elementary, so $\Phi(D)\le J$ using elementarity of $Z$ too. The form through $H/J$ has nonsingular mixed block on the two $a_i$ ($i=1,2$) and the two lifts: the diagonal vanishes and the off-diagonal entries equal $hJ$. Since $D/A$ is isotropic this gives a nonsingular scalar form on $M/A$ and hence on $W$. The nonzero form through $F/J$ vanishes on $E\times E$ and on $h$ against $W$; its radical is therefore one of the planes $I_v=\langle h,a_v\rangle$ (use $a_3=a+b+h$ in $W$). It kills the squares there since $\Phi(D)\le J$. Thus $R_v$ is proper by (1); all are proper by orders. A nonzero scalar annihilating $R_v/K$ gives the unique nonzero alternating form factoring through the two-space $W/I_v$. By injectivity from functionals to forms the annihilator has dimension one. The three forms are the nonzero members of the pencil generated by $t^*\wedge a^*,t^*\wedge b^*$ in the dual basis. Their hyperplanes cover $F$ (three lines in the common two-dimensional quotient), and the nonsingular supplement gives $m\ge3$.

In $F/K$ use
$$
f_i=[a_i,t],\quad w=[a,b],\quad k=[h,t],\quad z_i=[a_i,h],\quad
U_0=\langle w,k,z_1,z_2\rangle .
$$
The pencil is dual to $f_1,f_2$ and kills $U_0$, so $F/K=U_0\oplus\langle f_1,f_2\rangle$, $R_i/K=U_0+\langle f_i\rangle$ with $f_3=f_1+f_2+k$. In particular $J/K$ contains $U_0$ and some $f_i$. The two differences on $F/K$ send $w,k$ both to $z_i$, kill $z_1,z_2,f_i$, and send the other basis value $f_j$ to $w+k+z_i$. This is just equivariance of the alternating pairing, not requiring $F$ elementary.

We have $z_i\in K_MK/K$ since $a_i\in M$, and $w+k$ also belongs to that space: take a nonzero combination of $f_1,f_2$ in $J/K$ and apply a difference with the complementary nonzero coefficient, using $[J,M]\le K_M$. Thus $m-3\le\dim(K_MK/K)\le6-m$, because $U_0$ is spanned by these values and $w$. Hence $m\le4$. $\square$

### Lemma 20 (least witness; regular $m=4$)

This is impossible.

**Proof.** $F$ is non-elementary by r9 Theorem 16. If all $\Phi(R_i)$ equal $\Phi(F)$, this is also $\Phi(J)\le\Phi(H)$, so by equal orders we get descent. They generate $\Phi(F)$ since $R_i$ cover $F$ and squares generate. Thus $\Phi(F)\le K$ has order at least four and equals $K$ of order four. The $\Phi(R_i)$ are lines, at least two distinct, normal in $P$, so $K$ is central elementary. By transport $K_M=\Phi(H)$ centralizes $M$, hence $H,F$ are abelian. The intersection of the three $R_i$ is elementary since its squares lie in all the distinct lines. It has order 16 and therefore equals $F[2]$ since $|F^2|=4$. In particular $J[2]=F[2]$, giving $H[2]=F[2]$ by orders. Every $R_i[2]$ is this same subgroup, giving descent. $\square$

### Lemma 21 (least witness; regular $m=3$)

This is impossible as well.

**Proof.** In Lemma 19's notation $U_0$ is now one-dimensional and invariant, so fixed. The differences on $w$ give $z_1=z_2=0$. A nonsingular scalar form must be nonzero on $k$ (else $h$ is radical) and on $w$ (else $E$ is totally isotropic). Hence $w=k\ne0$ modulo $K$ and the differences on $f_i$ vanish, giving $[F,P]\le K$. Modulo $K$, comparing the squares of $b,b^{g_1}$ gives $h^2=1$ there, and inversion of $[b,g_1],[a,g_2]$ gives $[h,g_i]=1$ there. Also $[h,t^2]\in K$, so $K_M\le K$ and they coincide.

Put $B_0=\Phi(K)[K,P]<K$ by the fixed-functional argument in Lemma 18. Work modulo $B_0$. Then $K$ is central elementary and $F$ centralizes $D=P'$ because $[F,P]\le K$. We claim $F$ is elementary here. Indeed $a_i^2K$ belongs to $U_0$: the three squares of $a,b,ab$ modulo $K$ lie in the respective $R_i/K$ by the square formula, and also in $J/K$; at least two lie in $U_0$, and their sum differs from the third by $w$. Thus $a_i^2\in K\langle w\rangle$. Here $w^2=[a^2,b]=1$, $w^t=w$ since $F$ centralizes $D$, and $f_i^2=[a_i^2,t]=1$. These generators with $K$ suffice.

Upstairs $1<|\Phi(F)|\le |B_0|\le4$, using r9 Theorem 16. As in Lemma 20 the $\Phi(R_i)$ generate $\Phi(F)$ and cannot all coincide with it. Therefore $\Phi(F)=B_0$ has order four, is central elementary in $P$, and the $\Phi(R_i)$ are lines, at least two distinct. Thus $\Phi(K)=1$. The subgroup $\Phi(H)$ has order four, lies in $K=K_M$ and centralizes $M$ by transport. If it differs from $B_0$, then $K=\Phi(H)B_0$ centralizes $M$, hence also $N$ by transport; this contradicts $B_0=[K,P]\ne1$.

So $\Phi(H)=\Phi(F)=B_0$. We use a **calculation quotient only** by $B_0$, suppressing bars until the lifting step. In particular we do not use minimality, descent or isomorphism of overgroups in this quotient. Since $B_0\le K=K_M\le J$, the sections $W,E,F/K$ and the regular matrices do not change. Moreover $R$ commutes with quotient (commutators and the subgroup generated by squares do), so $R_i=\langle K,w,f_i\rangle$ by Lemma 19 with $K$ now of order two, central. We now have both $F,H$ elementary. From $[F,P]\le K$ central and $D=P'$ we have $[F,D]=1$; in particular $D'\le F$ is central elementary in $D$ and $w^t=w$.

For different $i,j$ in $\{1,2\}$, $g_i$ inverts $a_i$ and sends $a_j$ to $a_j h$ times a member of $F$. Expanding the commutator of $a,b$ and squaring the two transformed generators gives
$$
 [w,g_i]=[h,a_i],\qquad [a_i^2,g_i]=1,\qquad [a_i^2,g_j]=[h,a_i].
$$
Here $a_i^2\in F$ has order at most two and $h^2=1$. Since $a_i^2\in K\langle w\rangle$, if $a_i^2\in K$ the last identity gives $[h,a_i]=1$; otherwise the first two do. Thus $w$ is fixed by both basis involutions, $D$ and $t$, hence central; $k$ is central too because $kK=wK$. On each of the three directions
$$
 f_i^{g_i}=[a_i^{-1},t a_i]=[a_i,t]^{-1}=f_i
$$
using $[F,D]=1$ and $F$ elementary. So $[R_i,G_i]=\langle[f_i,t]\rangle$ in this quotient. These three values sum to zero by $f_3K=f_1f_2kK$ and centrality of $k,K$. They generate the nonzero line $K$ since $F=\langle K,w,f_1,f_2\rangle$, $[F,D]=1$ and $K=[F,N]$ here. Exactly two are nonzero.

Thus upstairs two of the $P$-normal subgroups $[R_i,G_i]\le K$ supplement $B_0$ in $K$, so equal $K$ by the fixed-functional argument, while the third lies in $B_0$. Their orders cannot differ. $\square$

### Theorem 22 (least witness; O1 is impossible)

**Proof.** Apply Lemmas 16–18 for O1p and Lemmas 19–21 for O1r. $\square$

## 6. The smallest intersection in O5-3

Throughout this section $|J|=2$, $|Q|=8$, and $H,F$ are abelian by Theorem 6. Thus $J$ is central and $[H,F]=1$ since $[H,N]\le J$ is central. Put $n=d(N)$. Here $|U|=|Z|=32$.

### Lemma 23 (least witness; the index-four residual quotient)

If $D/X_0$ is elementary then $t^4\in X_0$ and $\dim S=n-3$. If $X=D$, then $n=4$ and the module is regular.

**Proof.** In $P/X_0$ the subgroup $D/X_0$ is central; if elementary, $t^2$ centralizes $M$ there. Squaring an involution of $N\setminus D$ gives the assertion about $t^4$. If none exists, counting gives none in $M\setminus D$, so every $m_v^2$ equals $t^{-4}$ in the quotient. The product of the three $m_v$ lies in $D$ and $M/H$ is abelian, so $t^{12}\in X_0$, again sufficient. Hence $Z\cap 2Y\le Q$ since it is generated by $2Z$ and $t^4F$. It has order $2^{6-n}$, giving the formula. This norm argument is from `r12_no/review_2.md`, “Further exclusion”.

If $X=D$ then $E=L$, so $W$ is spanned by the orbit of $tB$: in the quotient by this orbit span, all vectors are in the sum of difference images. But products of three differences vanish, since the two generating differences commute and square to zero. Thus the quotient is zero. The orbit has size at most four and $n\ge4$, so it is a regular basis. $\square$

### Lemma 24 (least witness; $Q$ cannot have exponent four)

**Proof.** Suppose $Q\simeq C_4\times C_2$. Thus $H^2$ is a central line outside $J$. Lemma 5's proof applies on $Q/2Q$, by working modulo $FH^2$ instead of $F$, since the same formula for the shifted squares holds there. Thus $K_M\le H^2J$ is central elementary, so $|K|\le4$. Rank six is excluded by $Z$ being elementary. At rank five, $Z$ must be $C_4\times C_2^3$, so its characteristic index-two subgroup $Z[2]$ contains $\sum\eta_v Z$. The kernel of $\pi$ on $Z$ has order two and also belongs to $Z[2]$. Since $\pi Q=S$, this would make $Q$ elementary.

Suppose $n=4$ with the regular action. Then $L=E$, $S$ is a line and $\Delta U=2Y_M$ (rank zero modulo doubles and order eight). Thus $\Delta Y_M=U$ by the other rank formula and $X=D$. The possible $Z$ from the size table are $C_4^2\times C_2$, $C_4\times C_2^3$, $C_8\times C_2^2$. In the first case $\pi(Z[2])$ is an invariant line since $Z\cap2Y=2Z$ has order four; in the second case $Z[2]$ has index two and $Z\cap2Y\le Z[2]$ if $2Y$ is elementary. More generally in the second case $Z\cap2Y$ contains $2Z$, and if it contains a generator of order four, then $\pi(Z[2])=E$; we handle that possibility separately below. In the first case the invariant line must be the socle $S$ of the regular module, yielding $Q\le Z[2]$, impossible.

In the second case $Z[2]$ has index two. If $Z\cap2Y\le Z[2]$, use $\sum\eta_vZ\le Z[2]$ as before. Otherwise $2Y_M$ cannot be elementary, so $Y=C_8\times C_4\times C_2^2$ since $\exp(\Delta U)\le4$. In this type, if $Z=C_4\times C_2^3$ its exponent is four, hence it lies in $Y[4]$. The latter has type $C_4^2\times C_2^2$ and order 64. The group $Z$ would have to contain $Y[2]$ (both have 16 elements killed by two), so $Y/Z$ would be a cyclic quotient of $Y/Y[2]\simeq C_4\times C_2$. In particular the order-eight coordinate must map to a generator, and $2Y\cap Z$ has exponent two: doubles in $Z$ coming from $Y$ have order at most two since an odd order-eight coordinate cannot be cancelled modulo four by a coordinate of order four mapping to an even residue. This excludes the exception.

For $Z=C_8\times C_2^2$ we have $Z\cap2Y=2Z$; the invariant plane $\pi(Z[2])$ contains the socle. Choose regular directions $x,y$ with $a=\eta_x(tF)$ outside that plane after projection and $b=\eta_y(tF)$ in its preimage. Then $a$ has order eight, $b$ order at most four. The element $h=\eta_x b=\eta_y a$ has order at most four and projects to the socle, independent of $\pi a$. Hence $\eta_xY$ contains $\langle a,h\rangle$ of order at least 16. But $tF,a,b,h$ generate $Y$ by projection, and $\eta_yY=\langle b,h\rangle$ by $\eta_y^2=-2\eta_y$. Two elements of order at most four in this $Z$ generate a group of order at most eight since $Z[4]$ has cyclic double subgroup of order two. This contradicts equal image orders.

We are left with the plane, $\dim S=2$. Lemma 23 forces $D/X_0$ cyclic. Take a generator $dX_0$. Modulo $K$, $F$ is central elementary in $N$, and is generated by the commutators of $d,t,H$: only $[d,t]$ and members of $J$ occur. Hence $m\le2$, forcing $|K|=4$, $K_M=H^2J$, $K\cap J=1$. Consequently $[F,D]=1$. The action of $N$ on $F$ is generated by $t$ with order at most two since $K$ is elementary central in $N$. It is nontrivial since otherwise $K=\Phi(F)$ has order two. Thus $M$ acts on $H$ with order two. This action is already nontrivial on $Q$: otherwise $\eta_v^2Z=0$ and $\eta_vZ\le Q[2]$, whose projection cannot span $S$ since $\pi Q$ has dimension two and kills $2Q$. Hence $D$ centralizes $H$, as it acts trivially on $Q$. This makes $D$ abelian. Now $M$ centralizes $K$ since it moves $F$ by central factors of $J$ and $N$ by factors in $D$. Thus $[d,g_v]$ differs from $[d,m_v]$ by a central involution or the identity since $[d,t^2]\in K$ and $t^2$ centralizes $H$. For each acting direction $v$ inversion gives $[[d,m_v],m_v]=[d,m_v]^{-2}$. There are two such directions; their $[d,m_v]$ project to independent vectors in $S$, hence generate $H$ modulo $J$ by $Q/2Q\simeq S$. The actions of these lifts agree, so $[H,M]\le H^2$, contrary to $K_M=H^2J$. $\square$

### Lemma 25 (least witness; a moving elementary $Q$)

If $V$ acts nontrivially on $Q$ then it acts by three transvections with a common image line $O$ and different fixed planes. Moreover $K_M$ is elementary central in $M$ of order at most four. For each nonzero $v$, $\eta_v Z=\ker(\eta_v|_Q)$.

**Proof.** Each nonidentity involution in dimension three has a rank-one square-zero difference. Two commuting such differences have zero products: a nonzero product would force identical image lines by commutativity, but then the product vanishes. Thus the differences add, and the sum of two rank-one maps has rank at most one only when the image lines or the kernels coincide. A common fixed plane for all acting directions is impossible by the proof of Lemma 5: the two acting basis directions send $Z$ into that plane, and their shifted lifts have central squares modulo $F$ because $4\eta_v(tF)=0$ and $2\eta_w\eta_v(tF)=0$. Their commutator would have to generate the complement modulo the plane but would be inverted and therefore fixed. This excludes an action of order two too.

Hence $K_MJ/J=O$ and $|K_M|\le4$. Since $[H,D]\le J$ is central and $M$ changes $D$ by factors in the abelian $H$, conjugation fixes $[h,d]$ and shows $[[H,M],D]=1$. Thus a lift $h_0$ of $O$ in $H$ centralizes $D$. The character $v\mapsto[h_0,m_v]$ into $J$ is constant $h_0^{-2}$: on each direction some $[h,g_v]$ represents $O$ and is inverted by $g_v$, while $t^2$ centralizes $H$ since $[H,N]\le J$. Additivity gives both triviality and $h_0^2=1$. So $K_MJ$ is elementary and central in $M$.

Now $Q/O$ is a plane on which the three differences of $Q$ define the nonzero covectors $\ell_v:Q/O\to O$, linearly in $v$. For fixed $d\in D$, the map $v\mapsto\eta_v(dF)+O$ is linear and killed pointwise by $\ell_v$ since $\eta_v^2 Z=0$. Thus in coordinates dual to $\ell_v$ it is either zero or the unique nonsingular alternating matrix. It must be nonzero for some $d$: otherwise $[D,M]$ projects into $O$, and one commutator of basis lifts cannot generate $Q/O$. Thus there is a nonzero functional $\lambda:D\to\mathbb F_2$ and an isomorphism $v\mapsto u_v$ onto $Q/O$ such that
$$
[d,m_v]\bmod (K_MJ)=\lambda(d)u_v.
$$
Since $\eta_vZ$ contains $O$ this gives exactly the fixed plane. $\square$

### Lemma 26 (least witness; the moving case is impossible)

**Proof.** By transport $K$ is central elementary in $N$. In particular $N$ acts on $F$ through an elementary group, since $F$ is abelian and $[F,N]\le K$. The action of $M$ on $H$ has rank at least two by the faithful action on $Q$. Thus $[F,D]\ne1$, giving $J=[F,D]\le K$. Put $D_0=D\langle t^2\rangle$. Under an isomorphism $N\to M$ write $E'$ for the image of $D_0$ and $J'$ for the image of $J$. We have $[H,E']=J'$, $(E')'\le K_M$ since $D'\le J$ and $[D,t^2]\le K$. Hence $E'$ cannot contain $D$: otherwise a nonzero direction in $E'/D$ contradicts the displayed equation of Lemma 25. Thus $E'$ projects onto $V$, $D\cap E'=\ker\lambda$ by that equation and index two, and $J'\ne J$ since $E'$ acts nontrivially on $Q$. In particular $[H,D\cap E']=1$.

The action of $E'$ on $H$ has rank at least two, so the action of $D$ on $F$ does also, as $t^2$ acts trivially. The action factors through $D/X_0$, of order four, so has precisely rank two and $D/X_0$ is elementary. Now $N/K$ is generated by the central subgroup $X_0/K$ together with two generators of $D/X_0$ and $t$. The first two commute modulo $K$ by $D'\le J$. Hence $F/K$ has at most two generators, excluding $K=J$.

It follows that $K$ and $K_M$ both have order four, both contain $J$, and $K_M=J J'$. Commutation with $D$ on $F$ now gives a nondegenerate pairing
$$
F/K\times D/X_0\longrightarrow J:
$$
it is bilinear, of rank two by the action just found.

Here $X\ne D$. Otherwise the module is regular, so $\pi Q=S$ is a fixed line and $\pi O=0$. The three fixed planes of Lemma 25 contain $O$, so one of them is the kernel of $\pi$ on $Q$. This contradicts faithfulness on $E$, since that plane is $\eta_v Z$ on one direction. Thus $|X:X_0|\le2$. The map $v\mapsto[t,m_v]X_0$ is linear because $D/X_0$ is central, so on some nonzero direction $\eta_v(tF)\in Q$. Then $\eta_v^2(tF)=-2\eta_v(tF)=0$, so $\eta_v(tF)\in\eta_vZ$ by Lemma 25. Consequently $|\eta_vY|=4$. Equality of the orders gives $\eta_wY=\eta_w Z$ for **every** direction, proving $X=X_0$.

Now $K$ is central in $P$: $M$ moves $F$ by central elements of $J$ and $N$ by elements of the abelian $X_0$, so fixes $[F,N]$ and $\Phi(F)$. Likewise $N$ moves $H$ by central elements of $J$ and $M$ by members of $X_0$, so fixes $K_M$ pointwise. For $d\in D$ write $d^2=hf$ with $h\in H$, $f\in F$. The image $hJ$ is fixed in $Q$ since $\eta_vZ$ has exponent two. Thus $h\in K_M$ by the common fixed line $O$. Since $D'\le J$ is central elementary, $d^2$ centralizes $D$, hence so does $f$. The nondegenerate pairing gives $f\in K$. Therefore $d^2$ is central in $P$.

In particular $[d,t]^2=[[d,t],d]^{-1}\in J$. Since $D'\le J$ and the images of these commutators generate $F/J$ (use the abelian normal subgroup $D/J$ of $N/J$), $F^2\le J$. If nontrivial then $F^2=H^2=J$, giving descent by $\Phi(C_v)=J$ from $F\le C_v\le X_0$. Otherwise $F,H$ are elementary. Then $K=[F,N]$ has order four, so $[F,t]\not\le J$, and $N$ acts on $F$ with rank three. Hence $D$ acts nontrivially on $H$ by transport and $|M/D|=4$. Choose $d$ outside $D\cap E'$; its action on $H$ is nontrivial since $D\cap E'$ centralizes $H$. Yet $[d^2,m_v]=1$ and $H$ elementary give $[[d,m_v],d]=1$ on every direction. These $[d,m_v]$ span $H/K_M$ by Lemma 25 and $\lambda(d)=1$, contradiction. $\square$

### Lemma 27 (least witness; the fixed case)

Here $K_M=J$, $K$ is a different central line, $[F,D]=1$, and $D/X_0$ is elementary. Both kernel actions on their respective derived groups have order two. The map
$$
D/X_0\longrightarrow F/JK,\qquad dX_0\longmapsto [d,t]JK
$$
is an isomorphism of planes.

**Proof.** By Lemmas 24–26, $Q$ is elementary fixed, giving $1<K_M\le J$. Thus $|K|=2$, and $N/K$ has central elementary derived group. Since $D'\le J$ and $[X_0,N]\le JK$, the displayed map is a surjective homomorphism (compute in $N/JK$). The domain has order four, so $K\ne J$, and it is an isomorphism. Hence $[F,D]\le K\cap J=1$. The $N$-action is generated by $t$ and has order at most two since $K$ is central elementary. If $F$ is elementary it is nontrivial by $K\ne1$; otherwise we use the accepted class-two kernel exclusion `cosci/c1/test1/report.md`, H4.4. Transport gives the other action. $\square$

### Lemma 28 (least witness; the elementary fixed case)

The case $F$ elementary is impossible.

**Proof.** Write $[h,m]=l(hJ)b(m)$ in coordinates on $J$, with $l$ and $b$ nonzero functionals on $H/J$ and $M$, respectively. This is possible by Lemma 27. Write $[h,t]=u(hJ)$ also in $J$.

First $Z(N)\le X_0$. Indeed a central element lies in $C_N(F)=D\langle t^2\rangle$. For $d\in D$ we have $[d,t^2]=[[d,t],t]$ since $F$ is elementary. These values generate $K$ since $[d,t]$ generate $F$ modulo $J$ and $t$ acts nontrivially. As $D'\le J$, no element of $Dt^2$ can centralize $D$. The displayed isomorphism of Lemma 27 now gives the assertion. Thus every member of $Z(N)$ is $hf$ with $h\in H$, $f\in F$; commutation with $t$ requires $u(hJ)=0$ and $f\in C_F(t)$ separately since $J\cap K=1$. Also $C_F(t)/JK$ is a line.

Not every $h$ occurring in this way can centralize $M$. Otherwise the action on $Z(N)$ comes entirely from $C_F(t)$, which moves by $J$ and contains the central plane $JK$ with index two. So some nonzero direction fixes $Z(N)$ pointwise. Since $C_P(N)=Z(N)$ we have $Z(G_v)=Z(N)^{m_v}$, hence all directions fix $Z(N)$ by equal orders. Then $Z(N)=Z(P)=Z(M)$ by containment and orders, giving descent. In particular $b(D)=0$, since otherwise centralizing $D$ would force $l(hJ)=0$. We also obtain $u\ne l$.

Call a direction active if $b(m_v)=1$; there are two. Inversion of $[d,g_v]$ on an active direction gives $l([d,m_v]J)=0$: the shifted commutator differs by a factor in the central line $K$ since $[d,t^2]\in K$ and $[H,t^2]=1$. The mixed values add in $v$ modulo $J$, since $D'\le J$ and $Q$ is fixed. Thus $l$ kills $\sum\eta_v Z$ under $Q=H/J$, and $l$ must be nonzero on the commutator of the two active lifts. Consequently **no active $m_v$ has square central in $M$**: otherwise the square commutator formula with the other active lift forces that commutator into $\ker l$.

Suppose $X\ne D$. Then $|X:X_0|\le2$ and some direction has $[t,m_v]\in X_0$. On each such direction $[t^2,g_v]\in JK$ by expanding with $[t,g_v]\in X_0$ and $X_0$ elementary. Moreover $t^4$ centralizes $M$: on every direction $2\eta_v(tF)\in Q$ since $Z/Q$ is elementary, so $[t^2,g_v]\in X_0$; $t^2$ centralizes the elementary $X_0$, and $[D,t^2]\le K$ is central elementary. Thus $m_v^2$ is central on every direction with $[t,m_v]\in X_0$. Exactly one such direction is possible, the inactive one, denoted $v_0$; $X>X_0$ follows.

On $v_0$, $R(G_{v_0})\le JK$ by Lemma 1. On each active direction $C_v$ contains an $e\in D\setminus X_0$, so $R(G_v)$ contains $[e,t]\notin JK$ by Lemma 27. As all contain $K$, equal orders give $R(G_{v_0})=JK$ and $J\not\le R(G_v)$ on the active directions. The elements of $C_v\cap X_0$ commute with $t$ modulo $K$ on those directions, so $u$ kills $\eta_v Z$ for both. Their sum spans a plane in $Q$: it is killed by $l$ and has codimension at most one since $H$ is generated by $[D,M]$ and one commutator modulo $J$. Hence $u=0$ or $l$. The latter was excluded; the former makes $[X_0,N]\le K$ since $b(D)=0$, giving $R(G_{v_0})=K$, also impossible.

Finally if $X=D$, Lemma 23 gives the regular case and $\Delta U=2Y_M$. Since $F/J$ is elementary of order eight we have $Y=C_4^3\times C_2$, $Z=C_4^2\times C_2$ and $Q=Z[2]$. For any nonzero $v$ take $a=\eta_v(tF)$: its projection is outside the socle $S$, so $a$ has order four. Now $\eta_v Z$ contains $-2a=\eta_v a$ and also projects onto $S$, hence has dimension at least two. But the centralizer $C_M(H)$ is the preimage of the inactive direction and has derived group modulo $J$ equal to that direction's $\eta_v Z$. By transport $C_N(F)'=(D\langle t^2\rangle)'\le JK$ has order at most four, so $C_M(H)'J/J$ has order at most two **if** $J\le C_M(H)'$. Indeed $C_N(F)'$ contains $K$ by the earlier formula for $[D,t^2]$; this transports to $J=K_M$. This contradiction finishes the proof. $\square$

### Lemma 29 (least witness; the remaining $|J|=2$ data)

Necessarily $F=C_4\times C_2^2$, $H^2=J$, $F^2=K\ne J$, $Y=C_8\times C_2^4$, $2U=2Y_M$ and $U=C_8\times C_2^2$.

**Proof.** The squares follow from Lemmas 24–28. Now $\Delta U\simeq C_4\times C_2$, $2U\le\Delta U$ by Lemma 27, and $\Delta^2U\le2\Delta U$ by Lemma 1. Thus $\Delta(2U)=2\Delta U\ne0$ while $\Delta(2\Delta U)=0$, so $2U$ contains $2\Delta U$ properly. This excludes $n=6$. At $n=4$, $\dim S=1$ so the module is regular and $\Delta U=2Y_M$, $\Delta Y_M=U$ by ranks. This gives $2U=\Delta^2U\le2\Delta U$, impossible. Thus $n=5$ and $2U=2Y_M$ by order.

Suppose $Y=C_4^2\times C_2^3$. Since $2U=2Y_M$ is elementary of order four, it is precisely $(\Delta U)[2]$. The subgroup $A$ equals $H(A\cap F)$ and $A\cap F$ is elementary: an element there squares into $J$ by its order modulo $H$ and into the disjoint $K$ by membership in $F$. Hence $\Phi(A)=J$ and $\Phi(B)=K$, giving $t^4\in K$. Also $[F,t]$ is nontrivial on $A\cap F$ by $\Delta(2U)\ne0$. Thus commutation with $t$ and squaring are **different** nonzero functionals on $F$ into $K$. In particular $[D,t^2]=K$ since $[d,t^2]=[d,t]^2[[d,t],t]$ and the $[d,t]$ generate modulo $J$.

Consequently the first two paragraphs of the proof of Lemma 28 apply unchanged, giving $b(D)=0$. Transport shows that $l$ differs from the nonzero square functional $s:H/J\to J$. Inversion for the two active directions now says that $l+s$ kills the mixed image $\sum\eta_v Z$. Hence this image is a plane and $l+s$ is nonzero on the commutator of the two active lifts, exactly as before. In particular neither active lift has central square since the square identity would force $l=s$ on that commutator.

Again $X\ne D$ by Lemma 23. On any direction with $[t,m_v]\in X_0$ one has $[t^2,g_v]\in JK$ since $X_0^2=JK$ and $[X_0,t]\le JK$. Together with $t^4\in K$ this gives a central square for $m_v$. Hence exactly one such direction occurs, the inactive one. There $R(G_v)\le JK$; on both other directions $R(G_v)$ contains a member outside $JK$ by Lemma 27. Equal orders therefore force $J\not\le R(G_v)$ on both active directions. But $[d,m_v]\in H\cap C_v$ on each of them (since $m_v\in G_v$), so $s$ kills the mixed image as well. Two independent functionals $s,l+s$ cannot both kill a plane in a three-space. This excludes the type. The remaining type and $2U=2Y_M$ give the stated $U$. $\square$

### Theorem 29a (least witness; $|J|=2$ is impossible in O5-3)

**Proof.** Retain Lemma 29's data. Write $\mu,s_N$ for the two nonzero functionals on $F$ given by $[f,t]$ and $f^2$ in $K$, and use $l,b,s$ on $M$ as in Lemmas 28–29. By transport $\mu=s_N$ exactly when $l=s$. Every $tF$ mapping to a generator of $Y/Z$ has order eight: the factors of order two map into the subgroup of order two of this quotient.

First suppose $\mu=s_N$. Then $t^2$ centralizes $N$ by $[d,t^2]=[d,t]^2[[d,t],t]$. Thus $Z(N)=(Z(N)\cap D)\langle t^2\rangle$ since $C_N(F)=D\langle t^2\rangle$. The part inside $D$ lies in $X_0$ by Lemma 27, and its squares lie in $JK$. No element of $Z(N)$ outside $D$ therefore squares to one since $t^4\notin F$. For $hf\in W_1:=\Omega_1 Z(N)$ the two squares lie in the disjoint lines $J,K$, so both vanish. As $l=s$, the $h$ component centralizes $M$. The action of $M$ on $W_1$ comes from $F[2]$, which contains the central plane $JK$ with index two and moves by $J$. Some direction thus fixes $W_1$ pointwise, giving descent exactly as in Lemma 28 with the elementary centres in place of the centres.

Now $\mu\ne s_N$. Then $[D,t^2]=K$ and $b(D)=0$ by the centre argument of Lemma 29. As there, no active $m_v$ can have central square. We verify that $t^4$ is central, the only missing ingredient to repeat that proof. Since $X\ne D$ by Lemma 23 some line has $C_v\le X_0$, so all $R(G_w)$ have order at most four. On any line with $C_w\not\le X_0$ the calculation with $[e,t]$ from Lemma 29 gives $R(G_w)\cap J=1$. Write $z_w=[t^2,g_w]\in X_0$ by Lemma 23 and $D/X_0$ elementary. It belongs to $R(G_w)$ since $G_w/R(G_w)$ has central elementary derived group. Also $t^2$ centralizes $X_0$ since $[X_0,t]\le JK$. Therefore
$$
[t^4,g_w]=z_w^2\in J
$$
by $t^4\in X_0$ and $[X_0,M]\le J$. On the outside lines this is trivial by the intersection just proved. On the other lines $[t,g_w]\in X_0$, giving $z_w\in JK$ and again triviality. Furthermore $t^4$ centralizes $D$ since $[D,t^2]\le K$. Thus $t^4$ is central. Every line with $C_v\le X_0$ now has central $m_v^2$, and the two active lines are outside. As in the last paragraph of Lemma 29 this forces both $s$ and $l+s$ to kill the mixed plane, impossible. $\square$

## 7. O2: further layer restrictions

### Lemma 30 (least witness; O2b, the fixed layer)

In row 7 the action on $J/K$ is nontrivial. Consequently $K_M\ne K$ and $m=3$ or $4$.

**Proof.** By the split in §1 the five-space $W$ has regular basis $tB,a,b,h$ and fixed complement $c$, with $h$ lifted in $H$ and $a,b,c$ in $D$. Here $Q=S=\langle hB\rangle$ so $|J|=16$, $K_M\le J$. The difference $\Delta$ kills $2Y_M$ and has elementary image because $Y_M=C_4\times C_2^4$; $\Delta U$ has order two and vanishes modulo doubles by Lemma 1. Thus $\Delta U=2Y_M$, $A=X_0$ and $K\le J$. The scalar form through $H/J$ on $M/A$ has rank four and radical $cA$ since $D/A=\langle aA,bA,cA\rangle$ is isotropic and the mixed block pairs the first two nonsingularly with the lifts, the third trivially. Thus $m\ge2$ since a rank-four form and the rank-two form through $F/J$ (nonzero, vanishing on $E\times E$) occur on $W$.

We rederive the full row-7 table of r11 Lemma 11, not its order-specific conclusions. For **any** ordered basis $x,y$ of $V$, set $a_1=a=[t,g_x]$, $a_2=b=[t,g_y]$ and take $h$ lifting $\delta_x\delta_y(tB)$; changing basis preserves the regular description by the product formula for differences. In $F/K$ let
$$
 f_i=\beta(a_i,t),\quad z=\beta(c,t),\quad w=\beta(a,b),\quad k=\beta(h,t),
 \quad r_i=\beta(a_i,c),\quad u_i=\beta(a_i,h),\quad u=\beta(h,c).
$$
Letters in $\beta$ denote their classes in $W$. These ten values exhaust the unordered basis pairs. For $D_i$ the corresponding difference on $F/K$ and $i\ne j$,
$$
\begin{array}{c|cccccccc}
 & w & k & r_i & r_j & u,u_1,u_2 & f_i & f_j & z\\ \hline
D_i & u_i & u_i & 0 & u & 0 & 0 & w+k+u_i & r_i
\end{array} \tag{2}
$$
and $D_i q(a_i)=0$, $D_i q(a_j)=q(h)+u_j$. Indeed replace $t$ by $t+a_i$ and $a_j$ by $a_j+h$, fixing the other three vectors, and subtract the original entry. This uses only equivariance, bilinearity and polarization from (1); for example $f_j$ acquires the terms $\beta(a_j,a_i),\beta(h,t),\beta(h,a_i)$. No restriction on $\dim J/K$ is needed. Also $q(a_i),q(h)\in J/K$ since $a_i,h\in X$ and both $X/F,X/H$ are elementary.

Suppose $J/K$ fixed. Applying (2) and the square relations to $w,r_i,q(a_i)$, all in $J/K$, gives $u_1=u_2=u=q(h)=0$. Thus $h$ commutes with $D$ modulo $K$ and has square one there. For $i\ne j$, $[a_j,g_i]$ lies in $hJ$ since $[a_j,m_i]$ does and $[D,t^2]\le K\le J$. Inversion by $g_i$ fixes this element modulo $K$ (its square is trivial there). Since $J/K$ is fixed and $[h,t^2]\le K$, this gives $[h,m_i]\in K$. Hence $K_M=K$ by orders.

Now $\Phi(A)\le K$ since $A=HF$ and $[H,F]\le K_M$; transport gives $\Phi(B)\le K$, hence $t^4\in K$. If $[a,t],[b,t]$ both belong to $J$ then $\Delta(X/H)=0$ since $X=\langle a,b,X_0\rangle$ and $X_0/H=2Y_M$. Thus $\tau^2=1$ on $Y_M$ as $2\Delta=\Delta^2=0$, so the two lifts $m_i$ square into $H$ by squaring $g_i$. This makes the scalar form through $H/J$ have rank four even on the intrinsic hyperplane of elements squaring into $H$: it contains $aA,bA,m_1A,m_2A$. But its transport to $E$ has $h$ in its radical, impossible on a four-space. Therefore one $f_i$ lies outside $J/K$. The difference $D_i$ kills $f_i$ and $J/K$, hence vanishes. This forces $w=k$ and both differences vanish on the $f_i$, hence everywhere since $J/K$ has codimension one. Thus $r_1=r_2=0$. We need $w\ne0$ since otherwise all scalar forms vanish on $E\times E$ and have rank at most two.

Now the full pairing restricted to $E$ has just the nonzero value $w$ on $(a,b)$ among basis pairs. Each rank-four scalar form on $W$ therefore takes $w$ to one. Since $k=w$, its radical is spanned by $c+\xi h$ with $\xi$ its value on $(c,tB)$: this vector pairs trivially with every basis vector. Thus the radical $cA$ of the original rank-four form is carried **into $E$** by the kernel isomorphism. This gives $c^2\in H$ since $E$ is exactly the short hyperplane in $Y$ modulo doubles. We already have $a^2,b^2\in H$. Consequently the short hyperplane of $M/A$ contains $D/A$, and projects to a line of $V$.

The full pairing on that hyperplane has image of dimension one by transport from $E$. Yet $[a,b]K=w$ lies in $J/K$ and is nonzero, while for the projected direction some $[a,m_v]$ or $[b,m_v]$ is outside $J$ by the regular action. This is impossible. Finally $K_M=K$ would itself give $[J,M]\le K$, while $[J,N]\le K$ always. Nontrivial action on $J/K$ requires $m-1\ge2$, and $K>1$ gives $m\le4$. $\square$

### Lemma 31 (least witness; O2a, extreme layer dimensions)

Use $T=A\cap F$. Either $JK=T$ (long case) with $m=2,3$, or $K\le J$ (short case) with $m=3,4$. In the short case with $m=4$, $J$ must be elementary but not central.

**Proof.** This is about the rank-five O2a action, not the lift assertion of r12 Lemma 31 for O3. Here $\dim W=5$, $\dim E=4$, $\dim S=2$. By §1, $H/J=Q=S$ is a fixed plane, $|J|=8$, $[H,P],K_M\le J$, and $D/X_0=E/S$ is a plane. Write $B_v(d)=[d,m_v]J$: these are nonzero linear maps $D/X_0\to H/J$, adding in $v$, whose images together span. On at least one line $C_v\le X_0$. Also $\Delta$ kills $2Y_M$ and has elementary image, so $X/H$ is elementary and $F/J=\Delta U$ is a plane. Its image modulo doubles has rank one by Lemma 1, so $2Y_M\le\Delta U$, $A=HT\le X_0$, and $|T:J|=2$. Nilpotence of $\Delta$ modulo doubles on the invariant space $U/2Y_M$ gives $\Delta^2 U\le2Y_M$. Thus either $\Delta^2 U=0$, $K\le J$ (short), or $\Delta^2 U=2Y_M$, $JK=T$ (long). Squares in $D$ lie in $A\cap F=T$. Modulo $F$ each shifted $m_v^2$ is zero since $4tF=0$ additively and $2\eta_v(tF)=0$; hence $m_v^2\in T$. We have $2\le m\le4$ by $1<|K|=|K_M|\le8$. In the short case $[X_0,N],\Phi(X_0)\le J$, so if $m=2$ then $K=K_M=J=R(G_v)$ on the inside line, giving monotone descent.

**Long line test (also for calculation quotients).** Assume the preceding plane, lift and square data, the kernel isomorphism, $T=JK$, $|K|=2$, $K\cap J=1$. These hold in the long case with $m=4$. We need neither isomorphic overgroups nor minimality for this test. First $[F,D]=[J,N]=\Phi(F)=1$ by containment in the intersection. Hence $H,F$ are elementary and $N$ acts on $F$ with order two: the action is generated by $t$, with nonzero central displacement in $K$. If $M$ acts nontrivially on $J$, its order-two action on $H$ restricts faithfully there, so $D$ centralizes $H$ since $[J,D]=1$. The two active shifted lifts square into $T=JK$, and these squares are fixed by all of $M$: they are fixed by the respective lift and the action on $T$ has order two. Thus each lift's commutators with $M$ are fixed by that lift and hence by $M$, using the square identity. Also $D'$ is fixed since $D$ centralizes $H$ and $[D,M]\le H$. These commutators normally generate $H$, contradicting nontrivial action. Hence $J$ and $T$ are central. Since $T$ has index two in $F$ and the action is nontrivial, $C_F(N)=T$. Transport gives $C_H(M)$ of index two containing $J$. Thus $[h,u]=l(hJ)b(u)$ for nonzero $l$ on $H/J$ and additive $b$ into $K_M$. Whenever $l(B_v(d))=1$ we have $b(d)=b(m_v)=0$: use $d^2\in T$ central, then inversion of $[d,g_v]$ (it differs from $[d,m_v]$ by a central element of $K$ since $[D,t^2]\le K$ and $t^2$ centralizes $H$). Such pairs exist by spanning. For fixed good $v$ these $d$ generate $D$; for fixed good $d$ the two such $v$ are independent. Thus $b=0$, contrary to $|K_M|=2$.

**Short case with $m=4$.** Here $|K|=|K_M|=2$, both central lines in $J$. If $K_M=K$ and $\Phi(F)\ne1$, then $\Phi(H)=\Phi(F)=K$, and $[H,F]\le K$ gives $\Phi(X_0)=K$. Monotone descent by $\Phi$ of the derived subgroup on the line with $C_v\le X_0$ is impossible. Thus $\Phi(J)\le K\cap K_M$ vanishes. Suppose now $J$ is central. Then $[X_0,P]\le J$ gives $[X_0,X]=1$, so $X_0$ is abelian. We give the central-plane argument of r11 Lemmas 8–10 with this larger $J$.

Put $Z_N=\Omega_1(Z(N)\cap F)$ and similarly $Z_M$ in $H$. They contain $J$, with common quotient dimension $\rho=\dim F/Z_N=\dim H/Z_M\in\{1,2\}$ since $K\ne1$. Let $\ell$ be the nonzero doubling functional on $M/A$ into $2Y_M$, and $p$ its restriction to $D$, killing $X_0$. For any nonzero scalar $l$ on $H/J$ killing $Z_M/J$, the mixed matrix $l(B_v(d))$ is nonzero by spanning. The commutator pairing into $F/Z_N$ vanishes on $E_0(N)$ by $D'\le J$ and $[D,t^2]\le K$. Thus the scalar pairing on $M/A$ induced by $l$ vanishes on $\ker\ell\times\ker\ell$, so is $\ell\wedge\mu$ (pair with a vector off this hyperplane to obtain $\mu$). It also vanishes on $D\times D$. If $p\ne0$, change $\mu$ by a multiple of $\ell$ to vanish on $D$. Thus the mixed matrix is $p(d)\mu(m_v)$ if $p\ne0$, and $\mu(d)\ell(m_v)$ otherwise. In particular it has rank one.

Write $f_d=[d,t]$, $w_v=[t^2,g_v]$. Since $|U|=16$, $|\Delta U|=4$, $\Delta^2 U=0$, the kernel on $U$ equals $\Delta U$. Thus $dX_0\mapsto f_dJ$ identifies $D/X_0$ with $F/J$. With $a_v=[t,g_v]$, we have $w_v=a_v^t a_v\in F$ and $w_vJ=f_{a_v}J$ because $a_v^2\in J$ and $[F,D]\le K$. The $a_vX_0$ add with image of dimension at most one by §1. If $H,F$ are not elementary, squaring them yields the distinct lines $K_M,K$. The derived group of $L_v^*$ is normally generated by $D',[D,t^2],[D,g_v],w_v$, all in the abelian $X_0$ and changed under conjugation by factors in the elementary $J$. Since $[d,g_v]$ differs from $[d,m_v]$ by a central element of $K$, its squares give $K_M$ on exactly two lines by the mixed rank-one test (take $l$ to be squaring). The $w_v^2$ give $K$ on zero or two lines. Thus the three logarithmic orders of $\Phi((L_v^*)')$ sum to two or four, impossible.

It remains that $X_0$ is elementary, so $A$ and $B$ are elementary and $t^4=1$. Take $a\in T\setminus J$. The pairing $(d,e)\mapsto[f_d,e]$ on $D/X_0$ is bilinear into $K$, with
$$
[f_d,d]=[d^2,t]=[a,t]^{p(d)}. \tag{3}
$$
If $p=0$, $\rho=1$: otherwise the mixed matrices all vanish on the nonzero direction in $\ker\ell$ in $V$, violating faithfulness. Now (3) gives an alternating form of rank at most one since it factors on the first argument through $F/Z_N$. It is zero. Thus $C_N(F)=E_0(N)$ since $t$ acts nontrivially but $t^2$ acts trivially. Transport gives $C_M(H)=E_0(M)$. Choose $v,d$ with $l(B_v(d))=1$; necessarily $\ell(m_v)=1$. Yet $m_v$ centralizes $[d,m_v]$ by inversion of $[d,g_v]$ and $[H,t^2]=1$. This makes $[d,m_v]\in Z_M$ since $m_v$ generates $M$ modulo $C_M(H)$, impossible.

Let $p\ne0$. Then $[a,D]=1$ by taking a square in $aJ$ and using $D'\le J$ central elementary. We claim $[w_v,D]=1$ for all $v$. If some $\ell(m_v)=1$, its lift is shifted, so $m_v^2=w_v\in aJ$ by $t^4=1$ and $[F,t^2]=1$. All $w_vJ$ lie in this same line. Otherwise $E_0(M)$ is generated by the $m_v$ and $\ker p$ in $D$; these generators square into $J$, and their commutators are in $Z_M$ by the transported isotropy above. Thus $E_0(N)^2\le Z_N$ by transport, giving $a\in Z_N$ since some $d^2\in aJ$. Now (3) is alternating with a nonzero left radical (the class corresponding to $aJ$), so zero. This proves the claim.

Write $b_d(hJ)=[h,d]\in K_M$. Then
$$
\gamma_3(L_v^*)=\langle b_d(B_v(e)):d,e\in D\rangle. \tag{4}
$$
Indeed $D',[D,t^2]$ are central, $w_v$ commutes with $D,t^2,g_v$ by the claim and inversion, and $[e,g_v]$ commutes with $g_v,t^2$ and differs from $[e,m_v]$ by central factors. All remaining triples are central, giving (4). For $\rho=1$, every $b_d$ is a multiple of $l$, so (4) vanishes on one direction by the mixed matrix. For $\rho=2$, the separating functionals give $B_v(e)=p(e)h_v$ with $h_v$ running over the three nonzero vectors by faithfulness. For $p(e)=1$, $b_e(h_v)=[e^2,m_v]=[a,m_v]$ independently of $e$, so all $b_d$ with $p(d)=0$ vanish. The one remaining functional into $K_M$ has a nonzero kernel vector; (4) again vanishes on some direction. Equal orders and spanning now give $[H,D]=1$.

If $\rho=1$, two independent $m_v$ each fix some $[d,m_v]$ outside $Z_M$ by the mixed test and inversion. They thus centralize $H$, a contradiction. For $\rho=2$, take $d$ with $p(d)=1$. For every $u\in E_0(M)$ we have $[[y,u],u]=1$ for all $y\in M$: this follows from $[H,D]=1$ if $u\in D$, and otherwise $[y,u]J$ is a multiple of $[d,u]J=h_v$ since $E_0(M)$ is isotropic modulo $Z_M=J$. This class commutes with $u$ by inversion for $m_v$ and $[H,D]=1$. Transport to $N$ with $y=t,u=d$ gives $[a,t]=1$ by (3). Hence $a\in Z_N$, contradicting $\rho=2$. This excludes central $J$. $\square$

## 8. Residual abelian O5-3 cases

### Lemma 32 (least witness; residual module constraints)

Here $J$ has order four or eight, $Q$ is elementary fixed, $K_M\le J$ and $m\in\{2,3\}$. If $|J|=8$ then $n=5$ or $6$, $r=2$, $\dim S=1$, $\dim L=3$, $X/F$ and $X/H$ are elementary of order eight, and $K\le J$. For $n=5$ in this last case $Z=C_4\times C_2^3$.

**Proof.** The earlier nontrivial-intersection result and Theorems 6 and 29a leave abelian $H,F$ and $|J|=4,8$ ($S\ne0$ rules out $J=H$). If $Q$ were cyclic of order four its projection $S$ would be a line. By faithfulness each $\eta_v Z$ projects onto that line and would generate $Q$. But $(1+v)\eta_v Z=0$ would then say that all three directions invert $Q$, impossible. Thus $Q$ is elementary; a plane is fixed by Lemma 5 and a line by normality. This gives $K_M\le J$ and $m\ge2$ when $|J|=4$.

Suppose $|J|=8$. Then $\Delta U$ is a normal line in $P/H$, killed by $\Delta$, so $K\le J$. Commutation on $M$ into $H/J$ gives a rank-four form: the mixed block of $D$ against $V$ has rank two by faithfulness on $E$ and $Q\simeq S$, and $D$ is isotropic. The form on $N$ into $F/J$ has rank two since it vanishes on the hyperplane $E$ and is nonzero. Thus $m\ge2$ here too. Always $m\le3$ since $|F|=16$ and $K>1$.

Here each $\eta_v Z=Q$ and $\delta_v E=S$. Hence $I_v$ is generated by $S,\delta_v(tB)$, and $r=2$ by $\dim L\ge2$. The three vectors $\delta_v(tB)+S$ are the nonzero values of a linear map on $V$, all nonzero and thus distinct. Hence $\dim L=3$. Put $a_v=\eta_v(tF)$. Then $2a_v=-\eta_v a_v\in Q\cap 2Y=0$. These $a_v$ add modulo $Q$, so $X/F$ is elementary of order eight projecting isomorphically onto $L$. The norm containment $t^4\in X\Phi(D)$ (r9 Proposition 3a) now gives $t^4F\in2Z$ by projection, whence $Z\cap2Y=2Z$. Since $X/F\le Z[2]$ is disjoint from $2Z$, the type table gives $n\ge5$: at rank four, $|2Z|=4$ would require $Z=C_4^2\times C_2$ or $C_8\times C_2^2$, and both have $|Z[2]|=8$ with nontrivial intersection with $2Z$. At rank five $|2Z|=2$ forces the claimed type.

Finally the shifted squares $m_v^2$ are zero or $-4tF$ modulo $F$ since $2a_v=0$. Thus their images modulo $H$ are fixed by $\tau$ since both $t^4H$ and $FH/H$ are fixed. As $\Delta U$ has exponent two and the $m_v$ together with $D$ generate $M$, this gives $2\Delta Y_M=0$. The order of $X/H$ equals that of $X/F$. $\square$

## 9. A moving line one layer lower

Here we treat **O2b with $m=4$** and **O5-3 with $|J|=8$, $m=3$ and nontrivial $V$-action on $J/K$**. In both cases $H/J,F/J$ are lines, $K,K_M$ are normal lines in $J$, distinct by the moving action, and $B_0:=KK_M$ is central elementary. In O2b use Lemma 30 and in O5 use Lemma 32. In particular $X/F$ projects isomorphically to $L$, $X/H$ is elementary and $X_0\le A$ (in O2b $A=X_0$, in O5 use $\dim S=1$). Put
$$
a_v=[t,g_v],\qquad f_v=[a_v,t],\qquad z_v=[t^2,g_v]=a_v^t a_v=a_v f_v a_v.
$$
The relevant facts before centralization are $a_v^2\in J$ and $z_vJ=f_vJ$, as $a_v\in X$ and $[F,D]\le J$. Write $h\in H\setminus J$. Then $\delta_v(dB)=\lambda_v(d)hB$ on $E$, with the three $\lambda_v$ distinct nonzero linear functionals adding to zero. Indeed $S$ is a fixed line and the action on $E$ faithful. Also $\delta_v(tB)=a_vB$, with any two such vectors independent modulo $S$. The $a_v$ together with $X_0$ generate $X$.

### Lemma 32a (least witness; elementary kernels on the moving layer)

In these cases $H,F$ are elementary, $[J,D]=[H,F]=1$ and $t^4$ is central.

**Proof.** Since $[H,M]\le K_M$ is central, commutation with a fixed $h$ kills $H=M'$; similarly $F$ is abelian. Now $[J,D],[H,F],\Phi(J)$ lie in $K\cap K_M=1$. If $H,F$ are not elementary, squaring on each has kernel precisely $J$, as $J$ is elementary of index two. Squaring commutators then gives intrinsic scalar forms of ranks four and two, respectively, as in Lemmas 30 and 32 (the $F/J$ form vanishes on the hyperplane $E$). This contradicts transport. For $d\in D$, $[d,t^2]\in K$ and $t^2$ centralizes $F$ since $[F,N]\le K$ is central and $F$ elementary. Thus it fixes each $z_v\in F$. Squaring again gives $[t^4,D]=[t^4,g_v]=1$, proving centrality. In particular $X_0$ is elementary. $\square$

### Lemma 32b (least witness; the two actions have order two)

We have $[D,H]=1$ and $[M:C_M(H)]=[N:C_N(F)]=2$.

**Proof.** First consider O5. On $J/K$ of dimension two the action has order two, so there is a direction $x$ centralizing $J$ (use $[J,M]\le K_M$ disjoint from $K$). Commuting $h$ with $D$ defines a linear functional into $K_M$, independent of the lift of $hJ$. It is a multiple of $\lambda_x$: conjugate $[d,e]\in J$ by $m_x$; $d,e$ change by elements of the abelian $H$ which commute with $D$ modulo the central $K_M$. This gives
$$
\lambda_x(d)[h,e]=\lambda_x(e)[h,d]
$$
additively. If $[h,D]\ne1$, then $\lambda_x(a_v)=0$ for all $v$, since $a_v^2\in J$ and
$1=[a_v^2,m_x]=[[a_v,m_x],a_v]$.
In particular $[H,X]=1$. Also this forces $n=6$: the value on $a_x$ vanishes by $\delta_x^2=0$, the mixed values satisfy $\lambda_x(a_y)=\lambda_y(a_x)$ by commutativity, and $\lambda_y(a_y)=0$, so both independent functionals vanish on the three-space $L$ in $E$. Thus $n-1\ge5$.

We next prove $[F,D]=1$ in O2b and, in O5, under the temporary assumption $[h,D]\ne1$. In either situation $D/F$ is elementary and $A=X_0$ by orders. Thus $t^4=1$ since $\Phi(B)\simeq\Phi(A)=1$. Suppose $[F,D]\ne1$. For $d,e\in D$, $[d^2,e]=[[d,e],d]=1$ since $D'\le J$. As $d^2\in F$ and $C_F(D)=J$, this gives $d^2\in J$. The nonzero doubling functional of $M/H=C_4\times C_2^{n-1}$ therefore factors through $V$. On two independent directions $m_v^2\notin H$, so $z_v\notin J$ on both, by squaring $g_v t^{-2\epsilon_v}$ and using $t^4=1$ and $t^2$ centralizing $F$.

On each of these two directions $z_v$ is inverted, hence fixed, by $g_v$ and thus fixed by $m_v$. Since $F=\langle z_v,J\rangle$ and $[J,M]\le K_M$, we obtain $[F,P]\le B_0$ and hence $[F,X]=1$. We claim $[a_v,c]\in B_0$ for all $c\in D$ in O5, and for the extra fixed generator $c$ in O2b. In O2b $[c,g_v]\in J$ (use $\lambda_v(c)=0$ and $[D,t^2]\le K$), so $[c,g_v]$ commutes with $t$ modulo $B_0$. In O5, $[H,t]$ centralizes $M$ since $M$ changes $H$ by central elements of $K_M$ and $t$ by $X$ centralizing $H$. Therefore $[H,t]\le C_J(M)=B_0$ by the order-eight $J$ and the moving action. In both cases $[c,g_v]\in H$ commutes with $t$ modulo $B_0$, and commutes with $a_v$ there since $[H,D]\le K_M$. Comparing $[c,t]^{g_v}$ with $[c,t]$ modulo $B_0$ now gives $[c,a_v]\in B_0$, as claimed.

Conjugating this last commutator by $t$ gives $[f_v,c]=1$: $a_v$ changes by $f_v$, $c$ by an element of $F$, and $a_v$ centralizes $F$. Since some $f_v$ generates $F/J$, this contradicts $[F,D]\ne1$ (in O2b use also $D=\langle c,X\rangle$).

Whenever $[F,D]=1$, the action of $N$ on $F$ is generated by $t$, of order two since $[F,N]=K$ is central of order two. Transport gives the same order on $H$; as this action is already nontrivial on $J$, $D$ centralizes $H$. This also contradicts the temporary assumption in O5, proving $[H,D]=1$ there. To finish O5 without that assumption, $m_x$ fixes $H$: take $d$ with $\lambda_x(d)=1$, so $[d,g_x]\in H\setminus J$ is inverted and hence fixed by $g_x$. Since $[H,t^2]\le K$ and $[H,m_x]\le K_M$, the two factors must separately fix this element when the shift is used (conjugating a central line does not change it). As $m_x$ fixes $J$, this suffices. Thus the action of $M$ on $H$ is nontrivial of order two, as required. $\square$

### Lemma 32c (least witness; active and inactive directions)

Let $x$ be the inactive direction on $H$ and $y,z$ the active ones. Then $[D,M]$ centralizes $M$, $z_y,z_z$ are outside $J$, and $z_x\in J$. Moreover $[F,P]\le B_0$ and $z_y,z_z$ represent different classes modulo $B_0$.

**Proof.** As in Lemma 32b, $[d,g_v]\in H$ is inverted and hence fixed by $g_v$; disjointness of the two central lines implies it is fixed by $m_v$. It differs from $[d,m_v]$ by a factor in $K$, since $[D,t^2],[H,t^2]\le K$. On each active direction this makes $[d,m_v]$ fixed by all of $M$. As $D$ centralizes $H$, $M$ also fixes $D'$ by conjugating its commutators. These values for two active lifts and $D'$ generate $[D,M]$ by normal closure. Thus the commutator $[m_v,m_x]$ on either active direction cannot be fixed by $M$, since together with $[D,M]$ it normally generates $H$. Therefore $[m_v^2,m_x]=[[m_v,m_x],m_v]\ne1$. The shifted square is either trivial or $t^{-4}z_v$ (expand with $t^2$ centralizing $F$), so $[z_v,m_x]\ne1$ by Lemma 32a. As $m_x$ fixes $J$, both active values lie outside $J$. The $f_vJ$ add in $v$ since the $a_v$ add modulo $X_0$, $[X_0,t]\le J$ and $F/J$ is central. Thus $z_x\in J$.

As in Lemma 32b the two outside values give $[F,P]\le B_0$. Modulo $K$ the action on $F$ factors through $V$. Here $z_y$ is fixed by $y$ but $z_z$ is moved by $y$ since $z$ fixes it and $x$ moves it by a nontrivial element of $K_M$ (expand $[m_v^2,m_x]$ above). This proves distinctness. $\square$

### Theorem 32d (least witness; exclusion of both moving cases of §9)

**Proof for O5.** Each $C_v=X_0\langle a_v\rangle$ since $\eta_v Z=Q$. Hence $R(G_x)\le J$ by Lemma 1 and $f_x\in J$. On each active direction $R(G_v)$ contains $K$, $[J,m_v]=K_M$, and $z_v$ (squares commute modulo $R$). Thus $|R(G_v)|\ge8$; equal orders force $R(G_x)=J$ and $R(G_v)=B_0\langle z_v\rangle$ on the active lines. Modulo $B_0$ these are the three distinct lines of $F/B_0$. Each $g_v$ centralizes the corresponding group: it inverts $z_v$, and $g_x$ fixes $J$. Since $[N:C_N(F)]=2$, commutation with any representative outside this centralizer gives a nonzero functional on $F/B_0$ into $K$. Exactly one of the three $[R(G_v),G_v]$ is therefore trivial, impossible.

**Proof for O2b.** Here $[F,D]=[H,D]=1$ by Lemma 32b. Hence $D'$ is central in $P$ by conjugating the commutators of $D$, and $a_v^2$ is central by the square identity (commute with $M,N$ respectively). Also $[H,t]$ is central. Indeed $[J,t]\le K$, and $[h,t]\in B_0D'$ by (2), $D_i f_j=w+k+u_i$ for $i\ne j$: $[F,M]\le B_0$, $w=[a_x,a_y]$ is central, and $u_i=0$. It follows that $R(G_v)$ is generated by central elements and $f_v$: use $C_v=X_0\langle a_v\rangle$, $[X_0,N]\le K[H,t]$, $[a_v,D]\le D'$ and $X_0$ elementary central in $D$. We have $z_v=a_v^2 f_v$ and $g_v$ fixes $z_v$. Thus $[R(G_v),G_v]=\langle[f_v,t]\rangle$. The three values in $K$ add to zero since the $a_v$ add modulo $X_0$, $[X_0,t]$ is central, and $D$ centralizes $F$. Equal orders force all three trivial.

Now $C_J(M)$ and $C_J(N)$ are distinct hyperplanes of $J$: the first is proper by hypothesis, and $z_yz_z$ belongs to the second but not the first by Lemma 32c and the preceding paragraph. For propriety of the second, $t$ acts nontrivially on $F$ but fixes $z_y\notin J$. Their intersection is thus $B_0$, since $|J|=16$. In particular $D'\le B_0$.

Transport the centralizers of the derived subgroups. On $N$ this centralizer is $D\langle t^2\rangle$ with derived subgroup $D'K$: indeed $[D,t^2]=K$ since $[d,t^2]=[[d,t],t]$ and $F$ is generated by $[D,t]$ and the central $D'$. On $M$ the centralizer is $\langle D,m_x\rangle$, with derived subgroup containing $D'$, $K_M$ by transport, and an element outside $J$ by $\lambda_x\ne0$. Equal orders force $K\not\le D'$ and $K_M\le D'$ (the latter since the order is exactly $2|D'|$ and the intersection with $J$ already contains $D'$). Consequently $D'=K_M$.

Finally the intrinsic subgroups of elements squaring into $C_v$ are $L_v^*=\langle D,t^2,g_v\rangle$ by r11 Lemma 6, valid here since $D/F$ is elementary. Their derived groups are
$$
(L_v^*)'=B_0\langle [D,m_v],z_v\rangle.
$$
Indeed $[D,t^2]=K$, $D'=K_M$, and the indicated commutators differ from the shifted ones by $K$; the generated group is normal under these generators, since $D$ centralizes $X_0$, $[H,M]\le K_M$, $[H,t^2]\le K$, and $g_v$ fixes $z_v$. For $x$ the mixed image modulo $B_0$ is one line outside $J/B_0$ by the centralizer calculation. Since $z_x\in J$ the order is at most 16. On either active line $z_v\notin J$ and lies outside $H$, so the mixed image modulo $B_0$ has dimension at most one by equal orders; it has dimension exactly one by faithfulness. But the three mixed maps $D\to H/B_0$ add in $v$ by the commutator identity, $D'\le B_0$ and $[H,M]\le B_0$. Their projections to $H/J$ are distinct nonzero functionals. Hence their image lines coincide: two distinct lines with independent defining functionals would sum to a map of rank two. Thus $[D,M]B_0/B_0$ is only a line, and one further commutator of basis lifts cannot generate $H/B_0$ of dimension three (central in $M/B_0$). This is the final contradiction. $\square$

## 10. Two distinct moving planes in O2b

We retain the notation $a_v,f_v,z_v,h,\lambda_v$ of §9, but now assume O2b with $m=3$, so $|H|=|F|=32$, $|J|=16$, $A=X_0$, and $K_M,K$ are different normal subgroups of order four in $J$ by Lemma 30. Put $I=K_M\cap K$ and $B_0=K_M K$. Thus $[J,D],[F,H],\Phi(J)\le I$. In particular $H',F'\le I$ since $J$ has index two in both. We have $m_v^2\in F$: modulo $F$ the shifted square is zero because $tF$ has order four and $\eta_v(tF)$ has order at most two.

### Lemma 32e (least witness; intersection of the planes)

$|I|=2$.

**Proof.** If $I=1$ then $J=K_M\times K$ is elementary, $H,F$ are abelian, and they too must be elementary by the intrinsic squared-commutator ranks four and two as in Lemma 32a. Here $M$ centralizes $K$ and acts nontrivially on $K_M$, since it acts nontrivially on $J/K$. The action of $M$ on the elementary $H$ factors through $M/H$, hence consists of commuting operators. With $O=[K_M,M]$ the fixed line in $K_M$, write $\chi:M\to\mathbb F_2$ for the action character on $K_M$. For $b\in H$ put $\ell_b(u)=[b,u]O$ as a bit. Commuting the differences on $b$ gives
$$
\ell_b(u)\chi(w)=\ell_b(w)\chi(u).
$$
Since $K_M=[H,M]$, some $\ell_b$ is nonzero, hence equals $\chi$. On an acting direction $\chi(m_v)=1$ this says $[b,m_v^2]=[[b,m_v],m_v]\ne1$. Such a direction exists since $[J,D]=1$. But $m_v^2\in F$ centralizes $H$, a contradiction. $\square$

### Lemma 32f (least witness; the residual square problem)

The groups $H/I,F/I$ are elementary and $t^4\in I$.

**Proof.** First, whenever $I$ is given by one intrinsic rule in the two kernels, the kernel isomorphism descends modulo $I$. In that quotient $J/I$ is elementary of index two in both derived groups, which are abelian, so the intrinsic squared-commutator rank argument of Lemma 32a applies without any overgroup comparison. This yields the assertion on the derived groups and then $t^4\in I$ since $\Phi(A)\le I$ and $\Phi(B)$ corresponds.

In particular this works when $H'\ne1$, as $H'=F'=I$. Otherwise $H,F$ are abelian. It also works when $\Phi(K_M)[K_M,M]\ne1$, since this rule and its counterpart on $N$ are contained in $I$ by normality of the lines $K_M/I,K/I$. Thus suppose $K_M,K$ are elementary central in $M,N$ respectively. Then $F$ centralizes $B$ and therefore $H$ centralizes $A$ by transport (the actions have central elementary displacements). Hence $[H,F]=1$. If $J$ is elementary, nontrivial squares of $H,F$ are excluded by the same rank argument upstairs; then $\Phi(A)=1$ and $t^4=1$.

It remains to treat $J^2=I$. If $H^2$ has order two, both square subgroups equal $I$, an intrinsic rule. Otherwise $H^2=K_M$, $F^2=K$. The abelian group $A=HF$ thus has $\Phi(A)=B_0$ of order eight. Also $\Phi(B)=K\langle t^4\rangle$, since $B=F\langle t^2\rangle$ with $t^2$ centralizing $F$. This is elementary of order eight, so equals $F[2]=B_0$: the latter inclusion $B_0\le F[2]$ uses $K_M\le J$ and the equality of orders uses $|F^2|=4$. In particular $t$ centralizes $B_0$. On every line $z_v^2=[t^4,g_v]\in I$, since $z_v\in F$ and $B_0/I$ is central. The preimage of $I$ under squaring in $F$ is exactly $J$ by sizes. Therefore every $f_v\in J$.

This contradicts the regular table. Take $x$ acting trivially on $J/K$ and $y$ acting nontrivially. In $F/K$ write $a=a_x$, $b=a_y$ for the arguments of the pairing (their vectors are taken in $W$), $w=[a,b]K$, $k=[h,t]K$, and $D_x,D_y$ for the differences on $F/K$. The equivariance identities (2) and the associated square relations give
$$
0=D_xw=[a,h]K,\qquad
0=D_x(b^2K)=h^2[b,h]K,\qquad
0=D_x(f_yK)=w+k,\qquad D_y k=[b,h]K .
$$
Here $b^2\in J$ since $X/F$ and $X/H$ are elementary. The class $h^2K$ is nonzero because $H^2=K_M$ and $J^2=I$. Hence $k$ is moved and $[h,t]\notin B_0$ (both $K_M/I,K/I$ are normal lines), so $[h,t]^2\ne1$ since $F[2]=B_0$. But $h^2\in B_0$ is fixed by $t$, and $[h^2,t]=[h,t]^2$ since $H$ is abelian. This contradiction proves the lemma. $\square$

### Lemma 32g (least witness; recovering the overgroup layers without assuming quotient isomorphism)

The three $R_v=R(G_v)$ contain $B_0$ and are the inverse images in $F$ of the three lines of $F/B_0$. For
$$
T_v=[R_v,G_v]\Phi(R_v)
$$
exactly two have nontrivial image modulo $I$.

**Proof.** Work modulo $I$ until the final sentence, suppressing bars. We do **not** assume the three overgroups are isomorphic after taking this quotient. Their $R_v$ have equal orders here since $I$ was contained in the common $K$; these are the quotient $R$ values because the rule commutes with quotient. The plane $J/K$ moves, and $K_M,K$ are now distinct central lines. We have $[J,D]=1$, $H,F$ elementary, and $t^4=1$. The regular basis is unchanged since $I$ was contained in $F,H$. Choose $x$ acting trivially on $J/K$, hence fixing $J$. The argument in the first paragraph of Lemma 32b shows $[H,D]=1$: the functional is proportional to $\lambda_x$ and vanishes on $a_y$ for $y\ne x$, where $\lambda_x(a_y)=1$ by regularity. As at the end of Lemma 32b the inactive lift centralizes $H$. Therefore $M$ acts with order two on $H$. Lemma 32c now applies (its proof requires only this action on $H$, not transport of its order). Thus on the two active lines $z_y,z_z$ are outside $J$, representing distinct classes modulo $B_0$, and $z_x\in J$. Also $[F,P]\le B_0$. The conjugation calculation with the extra fixed vector $c$ in Lemma 32b gives $[F,D]=1$: indeed $[a_v,c]\in B_0$, whence $[f_v,c]=1$, and $[F,X]=1$. The action of $N$ on $F$ has order two since $K=[F,N]\ne1$.

Now the **O5 paragraph** of Theorem 32d through the odd-line comparison applies, using just equal orders of the $R_v$ in this quotient. In detail $R_x\le J$ of order eight, each active $R_v$ contains $B_0\langle z_v\rangle$ of order eight, and all have equal order. These three groups are elementary, correspond to the three lines modulo $B_0$, and $g_v$ fixes the corresponding group. A nonzero functional on $F/B_0$ is given by commutation with $t$, so precisely two images of $T_v$ are nontrivial. Lifting back is valid since $I\le K\le R_v$ and commutators and Frattini subgroups commute with quotient. $\square$

### Theorem 32h (least witness; O2b is impossible)

**Proof.** By Lemma 30 and Theorem 32d we need only §10. Since $|I|=2$, equal orders in Lemma 32g imply all $T_v$ are lines and two miss $I$. Now $\Phi(B_0),[B_0,N]\le I$ and lie in every $T_v$, so vanish. On the two lines missing $I$ also $[B_0,g_v]\le I\cap T_v=1$. These directions generate $P$ together with $N$. Thus $B_0$ is central elementary in $P$.

Here $H,F$ are abelian since $[H,M],[F,N]$ are central. If $F^2\ne1$, then $H^2=F^2=I$ by Lemma 32f. Either $J$ is elementary, impossible by the squared-commutator rank test, or $J^2=I$. In the latter case one $R_v$ is $J$ and all lie in $F$, so equal orders give $\Phi(R_v)=I$ on all three lines, a descent. Hence $H,F$ are elementary.

We have $[F,P]\le B_0$ by Lemma 32g's proof modulo $I$, and so $[F,X]=1$. The calculation with $c$ of Lemma 32b works upstairs for both basis directions: $[c,g_v]\in J$, $[J,t]\le K$ and $[H,D]\le K_M$, giving $[a_v,c]\in B_0$ and hence $[f_v,c]=1$. The images $f_y,f_z$ need not be used to generate all of $F$ here: the $z_y,z_z$ do generate it modulo $B_0$ by Lemma 32g. Also $[a_v^2,c]=1$ since $[a_v,c]\in B_0$, and $z_v=a_v^2 f_v$ since $a_v\in X$. Thus $[F,c]=1$, giving $[F,D]=1$ because $D=\langle X,c\rangle$.

The $N$-action on $F$ now has order two (generated by $t$ and with nontrivial central elementary displacement), as does the $M$-action on $H$ by transport. It acts nontrivially on $J/K$, and $D$ acts trivially there since $[J,D]\le I$. Hence $D$ centralizes $H$. We have $[H,t]\le B_0$: conjugation by $M$ fixes these values since it changes $H$ by central elements and $t$ by factors of $D$ centralizing $H$. The fixed space of $M$ in $J/K$ is precisely $B_0/K$. Therefore $t^2$ centralizes $H$. For either active lift the inverted commutators $[d,g_v]$ are in $H$ (as $[d,t^2]\in K\le J$), so are fixed by $g_v$ and by $m_v$. They differ from $[d,m_v]$ by central factors in $K$. Thus $M$ fixes $[D,M]$ as in Lemma 32c. Since $H$ is normally generated by this subgroup and one commutator of the two active lifts, its displacement under an action of order two has order at most two: only the displacement of that one commutator is needed, and it is central. This contradicts $[H,M]=K_M$ of order four. $\square$

## 11. The fixed index-two layer of O5-3

Assume $|J|=8$ in O5-3. By Lemma 32 and Theorem 32d, $J/K$ is fixed: when $m=2$ it is just a normal line. We keep $a_v,f_v,h,\lambda_v$ from §9 but **not** its moving hypothesis or distinct kernel lines. Write $a=a_x$, $b=a_y$ for independent directions. We use the same letters for their classes in $W$ when evaluating the commutator pairing $\beta$ of $N/K$. Then $L=\langle a,b,h\rangle$ in $W$, and $\lambda_x(a)=\lambda_y(b)=0$, $\lambda_x(b)=\lambda_y(a)$ by the involution and commutativity relations. Call the latter bit $\epsilon$. When it is one we may choose the extra vectors of $E$ in the common kernel of $\lambda_x,\lambda_y$. When it is zero, $n=6$ by independence, and the two extra vectors in $E$ can be chosen dual to these functionals.

### Lemma 32i (least witness; the common layer)

$\beta(h,E)=0$, $h^2\in K$, $K_M=K$.

**Proof.** The pairing of $E$ with itself takes values in $J/K$, fixed by $V$. Thus equivariance says
$$
\lambda_v(d)\beta(h,e)=\lambda_v(e)\beta(h,d)\qquad(d,e\in E).
$$
This forces $\beta(h,E)=0$ because the two functionals are independent. Choose $d\in D$ and a direction with $\lambda_v(d)=1$ and $d^2\in J$. If $\epsilon=1$ take $d=b$, $v=x$ (both $X/F,X/H$ elementary). Otherwise $n=6$, $D/F$ is elementary and the kernel of doubling $D\to 2Y_M$ has index at most two, so cannot be killed by both functionals. Then $[d,g_v]\in hJ$ since $[D,t^2]\le K$. Comparing $(d^{g_v})^2$ with $d^2$ modulo $K$, using the fixed $J/K$ and the vanishing just proved, gives $h^2\in K$. On **each** direction some $[e,g_v]$ belongs to $hJ$ and is inverted, hence fixed modulo $K$. Since $J/K$ is fixed and $[H,t^2]\le K$, this gives $[H,M]\le K$. Also $\Phi(H)\le K$, so equality $K_M=K$ follows by orders. $\square$

For a kernel $T$ let $O_T$ be the image in $T/\Phi(T)$ of the elements squaring into $T'$. The two subspaces correspond under any kernel isomorphism, as do the restrictions of the full pairings into $F/K,H/K$. In particular the dimensions of their value spans agree. Without any transport assumption on $J$, **the values on pairs of elements of $D$ agree literally modulo $K$**.

### Lemma 32j (least witness; $n=5$ is impossible)

**Proof.** Here $\epsilon=1$ and $Z=C_4\times C_2^3$. Take $cF$ of order four generating $Z$ modulo $Z[2]$. Since $\pi Z[2]=L$ by orders and Lemma 32, $D=\langle c,a,b,X_0\rangle$ (the same assertion holds before projection since $Z[2]=(X/F)+2Z$). The vectors $aA,bA$ are independent in $M/A$: $A/H=2Y_M$ and the image of $X/H$ modulo doubles has dimension two by Lemma 1, with $X_0\le A$. They belong to $O_M$.

First let $Y=C_4^2\times C_2^3$. Then $O_N=L$, so the pairing on $O_N$ has value span generated by the single element $[a,b]K$ by Lemma 32i. The three-space $O_M$ cannot be $D/A$: otherwise $2U=0$ and all the shifted squares $m_v^2$ lie in $F$ by Lemma 32 and exponent four, so $2Y_M$ would be contained in the line $X_0/H$. Thus $O_M$ contains a vector projecting to a nonzero $v$. Its pairing with $a$ or $b$ is outside $J/K$ by $\epsilon=1$. Together with the same $[a,b]K$ as before, this gives strictly larger span, impossible.

Now let $Y=C_8\times C_2^4$. Then $O_N=E$: the four-dimensional short space is contained there since elements of order dividing two have even coordinate in $Y/Z$. Every scalar form on it is singular by Lemma 32i. But $tF$ has order eight and $t^4F=c^2F$ generates $Z\cap 2Y=2Z$, disjoint from $Q$. Thus $c^2H\in 2Y_M$ is outside $X_0/H$, the unique line therein. Hence $cH$ has order eight and $cA\notin O_M$ (adding a double cannot shorten an odd order-eight coordinate). The hyperplane $O_M$ therefore projects onto $V$. Its two exterior lifts and $aA,bA$ have nonsingular mixed block for the scalar pairing into $H/J$ by $\epsilon=1$, contradicting transport. $\square$

### Lemma 32k (least witness; the six-dimensional action)

For $n=6$ we must have $m=3$, $[F,P]\le K$ and $J=D'K$.

**Proof.** Here $Y=C_4\times C_2^5$, $O_N=E$, $A=X_0$, and $D/F=E$. Put $W_0=O_M$, a hyperplane. If it contained $D/A$, then its pairing would include $D'K/K$ (the full pairing image on $E$), plus a mixed value outside $J/K$ by faithfulness since it projects to a line. This contradicts transport. Hence $W_0$ projects onto $V$ and $D_0=\{d\in D:dA\in W_0\}$ has index two in $D$. Choose $d\in D\setminus D_0$. Then $d^2\in F\setminus J$, and $[d^2,M]\le K$ since $M/K$ has central elementary derived group. The fixed action on $J/K$ gives $[F,P]\le K$.

Let $k=\beta(h,tB)\in J/K$. Equivariance, now with the entire $F/K$ fixed, gives
$$
\beta(a_v,e)=\lambda_v(e)k\qquad(e\in E)
$$
by expanding on $(tB,e)$ and using Lemma 32i. Choose two extra basis vectors $c,d_1$ in $E$ as specified at the start of §11 and write $z=\beta(c,d_1)$. Then the full image on $E$ is $\langle k,z\rangle$. The restriction to $W_0$ has a value outside $J/K$ because the independent functionals cannot both vanish on $D_0$, and the restriction also contains $k$: the images of $a,b$ belong to $W_0$ by $X/H$ elementary, and at least one of their two rows pairs to $k$ on $D_0$. Consequently if $k\ne0$, equality of image dimensions gives dimension two, yielding $m=3$ and $J=D'K$.

Suppose $k=0$. The same comparison forces $z\ne0$ and the $W_0$-image to be a single line outside $J/K$. In this case $\epsilon=0$: otherwise the two vectors $aA,bA$ and two lifts in $W_0$ give a rank-four scalar restriction into $H/J$, whereas all scalar restrictions on $E$ have rank at most two. Both $a$ and $b$ commute modulo $K$ with $D$ by the displayed formula. They also pair trivially with $W_0$ on the $M$ side: their values there lie in $J/K$ since both $\lambda$'s kill $a,b$, and the image line misses $J/K$. Thus the full pairing on $M/A$ has common radical of dimension at least two ($aA,bA$ are independent since $A=X_0$).

On $W$ the common radical is contained in $E$ since the nonzero form through $F/J$ vanishes on $E\times E$. Inside $E$ the restricted radical is exactly $\langle a,b,h\rangle$ by $z\ne0$. Pairing this subspace with $tB$ has values $f_xK,f_yK,0$, so the first two span at most one dimension by transport of the common radical. These values add in $v$ because the $a_v$ add modulo $X_0$ and $[X_0,t]\le K$ when $k=0$. Some $f_v\in K$ follows. On this direction $[a_v,M]\le K$ by the common radical just found ($a_v$ agrees with $a,b$ or $ab$ modulo $X_0=A$). Thus $[a_v,g_v]\in K$ as $[a_v,t^2]\in K$, and $a_v^2\in K$ by inversion. Now $C_v=X_0\langle a_v\rangle$, $[X_0,N]\le K$, $\Phi(X_0)\le K$, and $[a_v,N]\le K$. Lemma 1 gives $R(G_v)=K$, a forbidden monotone descent. This eliminates $k=0$. $\square$

### Theorem 32l (least witness; $|J|=8$ is impossible in O5-3)

**Proof.** It remains to exclude Lemma 32k, where $K=K_M$ is a central line. As $D/F$ is elementary the intrinsic subgroups $L_v^*=\langle D,t^2,g_v\rangle$ of r11 Lemma 6 are available. Their derived groups are in $X_0$: use $D'\le J$, $[D,t^2]\le K$, $[D,g_v]\le H$ and $[t^2,g_v]\in F$. Moreover $[X_0,L_v^*]\le K$ by Lemmas 32i and 32k, $[H,t^2]\le K$ and $K_M=K$. Also $\Phi(X_0)\le K$. Thus both $\gamma_3(L_v^*)$ and $\Phi((L_v^*)')$ lie in $K$. Each rule vanishes on all lines: otherwise equal orders give the common line and descent using $R$ on the kernels.

Hence $D'$ is elementary and centralizes $M$ since the $L_v^*$ together generate $\langle M,t^2\rangle$. Thus $J=D'K$ is elementary central in $M$. For each $v$ choose $d$ with $\lambda_v(d)=1$. The element $[d,g_v]\in H\setminus J$ is central in $L_v^*$ by the vanishing of the third commutator. It therefore centralizes both $D$ and $m_v$. Together with $J$ it generates $H$, so $H$ centralizes $M$. Also $H$ is elementary since $(L_v^*)'$ is elementary. This contradicts $K_M>1$. $\square$

## 12. Further restrictions in O2a

Return to the notation of Lemma 31, including $T=A\cap F$, $C=J\cap K$. We use the mixed maps
$$
B_v:D/X_0\longrightarrow H/J,\qquad dX_0\longmapsto[d,m_v]J.
$$
These are $\delta_v$ on $E/S$ under the usual identifications. They add, are all nonzero and any two images span $H/J$. In row 8 every nonzero argument has either all three values zero or all three nonzero and distinct (r11 Lemma 2). The intrinsic short hyperplane in $N/B$ is $E$, and $L_v^*$ again has the description of r11 Lemma 6.

### Lemma 32m (least witness; no shared $K$ in the short case)

If $K\le J$ then $K_M\ne K$.

**Proof.** Suppose $K_M=K$. In $N/K$, $[H,D]=1$ and $F$ is central, so $D'K/K$ is spanned by at most one vector $w$ (the commutator of two basis lifts of the plane $D/X_0$). Here $\Phi(X_0)\le K$ since $H/K,F/K$ are elementary and commute. Put $k(hJ)=[h,t]K$ on $H/J$ and $\lambda(d)=[d,t]J$ on $D/X_0$. The latter identifies $D/X_0$ with $F/J$: $\Delta U$ has order four, $\Delta^2U=0$ and $|U|=16$. Write $p_v:F/J\to J/K$ for commutation with $m_v$ modulo $K$. This is well defined since $[J,M]\le K$, and kills $T/J$ since $T\le A$ and $[A,M]\le K$. Equivariance of the pairing of $N/K$ gives
$$
p_v(\lambda(d))=k(B_v(d))+\beta(dB,\delta_v(tB)),
$$
where the last term belongs to $\langle w\rangle$. This uses $\beta(S,E)=0$. On any inside direction $C_v\le X_0$ we have $R(G_v)/K\le k(H/J)$ by Lemma 1, with equality if $C_v=X_0$. In particular $k\ne0$ by monotone descent.

As in Lemma 32k the intrinsic short hyperplane $W_0$ of $M/A$ cannot contain $D/A$: it would have the full restricted image $D'K/K$ plus a mixed value outside $J/K$, contrary to transport from $E$. Hence $W_0$ projects onto $V$. It contains $X_0/A$ since $F/J$ is elementary. Its full pairing image has dimension $\dim\langle w\rangle$ and contains all images of $p_v$, since $[F,D]\le K$. Thus $w\ne0$: otherwise $p_v=0$ for all $v$ and the formula forces $k=0$ by spanning.

In row 8 each outside $C_v$ contains an $a_v$ nonzero modulo $X_0$. Thus $R(G_v)/K$ contains $w$ by pairing $a_v$ with $D$, a value outside $J/K$ by pairing it with $t$ (use $\lambda$), and $k(B_v(D))$ by pairing $C_v\cap H$ with $t$ (use $F\le C_v$ and $[D,m_v]F/F=\eta_vZ$). Its dimension is at most two by comparison with the inside line. Thus both outside image lines of $B_v$ map under $k$ into $\langle w\rangle$. They span $H/J$, which contradicts the required rank of at least two for $k$.

In rows 1–6 the last term of the displayed formula is zero, so the images of the $p_v$ span the image of $k$, necessarily a line. Thus the restricted image on $W_0$ is a line inside $J/K$. Choose $e\in D$ representing the nonzero vector of $(W_0\cap D/A)/(X_0/A)$ and $d$ complementary modulo $X_0$. Then $B_v(e)=0$ for all $v$, so $v\mapsto B_v(d)$ is an isomorphism onto $H/J$. Choose $f\in F\setminus T$. The full $M$ pairing has zero common radical: modulo $J$ its radical is precisely $\langle eA,fA\rangle$ by the nonsingular mixed block on $d$ and the two exterior lifts. Pairing with $d$ kills the coefficient of $e$ since $[e,d]K=w\ne0$ and $[f,d]\in K$. Finally some $p_v(fJ)$ is nonzero. But on the $N$ side $\ker k$ gives a nonzero common radical vector in $S$ since $\beta(S,E)=0$. This contradicts transport. $\square$

### Lemma 32n (least witness; long $m=2$)

The long case with $m=2$ is impossible.

**Proof.** Now $K_M=J$, $|K|=8$, $|C|=4$, $T=JK$, and $T/C$ is central elementary since it is generated by the two normal lines. Both $R_2(M)$ and $R_2(N)$ of Lemma 10 lie in $C$. On an inside line ($C_v\le X_0$), $R(G_v)\le T$ so $R_2(G_v)\le C$. Hence equality of the two kernel values with $C$ gives monotone descent and they have order at most two.

Suppose they are distinct lines. Then $C$ is central elementary, so $[J,N],[K,N]\le C$ imply $T$ centralizes $F$ and $F$ is abelian since $F/T$ is cyclic. So too is $H$. The action on $F/J$ of $t$ has difference image and kernel $T/J$: it is the nonzero nilpotent difference $\Delta$ on the plane $\Delta U$, with image $2Y_M$. Thus for $f\in F\setminus T$, $[f,t]$ generates $K/C$ and has square $[f^2,t]=1$ since $f^2\in C$. Hence $K,J$ are elementary. As in Lemma 11, $M$ acts on $J$ by a nonzero character $\chi$ since $C$ is central of index two and $[J,M]=R_2(M)$. Some $h\in H$ has $u\mapsto[h,u]C$ nonzero, since $[H,M]\le C$ would make $M$ fix $[H,M]$ and all squares of $H$, hence $J$. Commuting the actions on the abelian $H$ identifies this map with $\chi$ and gives $[h,u^2]\ne1$ in $R_2(M)$ whenever $\chi(u)=1$. But **all** squares in $M$ lie in $A=HT$; $[H,A]\le[K,N]\le R_2(N)$ by $T=JK$ and $H$ abelian. This rules out the distinct lines.

Thus both $R_2$ values are a common subgroup $O$ of order at most two. Work modulo $O$, suppressing bars. The new $J,K$ are elementary central in $M,N$ respectively; $C$ is central in $P$. The equalities of orders of the $R_2(G_v)$ persist since all contain $O$ by monotonicity. The kernel isomorphism persists, but no overgroup isomorphism is assumed in this quotient. Since $[H,M]\le J$ central in $M$, $H,F$ are abelian.

First $J$ is central in $P$. Otherwise $C_J(t)=C$ since $C$ has index two in $J$. Then $\Phi(H)\le C$, as $t$ changes $H$ by elementary elements of $J$ in the abelian $H$. Modulo $C$ the map $b_d(hJ)=[h,d]C$ is bilinear on $D/X_0$ and $H/J$ since $[H,F]\le C$. The identity
$$
[d^2,m_v]=[d,m_v]^2[[d,m_v],d]
$$
gives $b_d(B_v(d))=0$ since $d^2\in T$ and $[T,P]\le C$. Thus for each $v$ the form $b_d(B_v(e))$ on the plane is alternating. A rank-one map $d\mapsto b_d$ makes every such form zero (an alternating binary plane form cannot have rank one), contrary to spanning. Rank two makes all three the unique nonzero alternating form, contrary to additivity. Hence $[H,D]\le C$. Conjugating $[h,d]$ by $t$ gives $[h,[d,t]]=1$ since $J$ centralizes $M$ and $C$ is central. Thus $[H,F]=1$ since $F$ is generated by these values and $D'\le J$. For an inside direction $v_0$ we now have $[H,m_{v_0}]\le C_J(t)=C$ by conjugating these commutators by $t$ ($[m_{v_0},t]\in X_0$). The maps $hJ\mapsto[h,m_v]C$ add, since $[H,D]\le C$; each kills $B_v(D)$ by inversion of $[d,g_v]$ modulo $C$ (use $[D,t^2]\le K$, $T/C$ central elementary, $[H,t^2]\le C$). The other two maps coincide, hence vanish by spanning. This contradicts $J=K_M$ since $\Phi(H)\le C$.

Now $[H,X]=1$ as $[H,P]$ is central. We show $[F,X]=1$ too. Only row 8 needs consideration since $X_0$ is abelian. On its inside line $R_2(G_{v_0})$ has order at most two: $R(G_{v_0})\le T$ and $T$ is elementary central in $N$ with $J$ central of index two. Choose $e\in X\setminus X_0$. If $[e,t]\in T$, adjust $e$ by a member of $F$ to have $[e,t]\in J$ using the difference on $F/J$ above. Then $[e,N]\le J$ central, giving $[e,F]=1$. Otherwise choose $e$ in an outside $C_v$ (the condition is unchanged modulo $X_0$). Then $[e,t]\in R(G_v)$ generates $F/T$. If $[F,e]\ne1$, then $[[e,t],e]\ne1$ in $C$ since $T$ centralizes $N$, whereas $[[e,t],t]\notin J$ by the difference on $F/J$. This contradicts $|R_2(G_v)|\le2$. Thus $[F,X]=1$, so $M$ fixes $[F,N]$ and $\Phi(F)$ as it moves $F$ by central elementary elements and $N$ by elements centralizing $F$. Therefore $T$ is central elementary.

If $O\ne1$, $R_2(G_v)$ is now trivial in the quotient on the inside line, giving monotone descent upstairs. Otherwise $T$ is central elementary upstairs. Its index in $F$ is two, hence $\Omega_1(Z(M)\cap H)$ has index two in $H$ by transport and $K_M\ne1$, and contains $J$. Write $h^2=l(hJ)s$, $[h,u]=l(hJ)b(u)$ in additive coordinates on $J$ for the resulting functional $l$ and additive $b$. For any pair with $l(B_v(d))=1$, $d^2\in T$ gives $b(d)=s$, and inversion of $[d,g_v]$ gives $b(m_v)=s$ since the shift changes the commutator by central involutions and $t^2$ centralizes $H$. A good pair exists by spanning. For fixed good $v$ the good $d$ generate $D$, and for fixed good $d$ there are two independent good directions. Thus $K_M\le\langle s\rangle$, impossible. $\square$

### Lemma 32o (least witness; short $m=4$, squares)

In the short case with $m=4$, $H,F$ must be elementary and $t^4=1$.

**Proof.** By Lemmas 31 and 32m, $K_M,K$ are distinct central lines, $J$ elementary noncentral, and $[J,D]=[H,F]=1$ since these lie in both lines. Also $H,F$ are abelian by centrality of $[H,M],[F,N]$. Suppose $H^2=K_M$, $F^2=K$. Squaring commutators gives corresponding nonzero scalar forms. On $N$ this form vanishes on $E\times E$ since $D'\le J$; hence on $M$ it vanishes on the intrinsic short hyperplane. As in r11 Lemma 8 it is a wedge of the doubling functional and another functional. Since it also vanishes on $D\times D$, the two restrictions to $D$ are dependent. Its mixed block on $D\times V$ therefore has rank at most one, and exactly one since the $B_v$ span $H/J$ and $J^2=1$.

Put $z_v=[t^2,g_v]\in F$, $a_v=[t,g_v]$. As in r11 Lemma 7, $z_vJ=[a_v,t]J=\lambda(a_v)$ with $\lambda:D/X_0\to F/J$ the isomorphism in Lemma 32m (its kernel computation needs only the short case). Indeed $z_v=a_v^t a_v$, $a_v^2\in J$, and $[F,D]\le K\le J$. These classes add in $v$ since $a_vX_0$ do. The derived group of $L_v^*=\langle D,t^2,g_v\rangle$ lies in the abelian $X_0$ and is normally generated by $D'$, $[D,t^2]\le K$, $[D,g_v]$ and $z_v$. Conjugation changes each by factors of $J$, which do not affect squares. Also $[d,g_v]$ differs from $[d,m_v]$ by a factor in $K$, using $[D,t^2]\le K$. Thus $\Phi((L_v^*)')$ receives a $K_M$ contribution on exactly two lines by the mixed rank, and an independent $K$ contribution from $z_v^2$ on zero or two lines. The three logarithmic orders sum to two or four, contrary to equal orders. This proves elementarity. Now $A\le X_0$ is elementary and so is $B$, giving $t^4=1$. $\square$

### Lemma 32p (least witness; short $m=4$, displacement identities)

Keep the hypotheses of Lemma 32o. Put $B_0=KK_M$ and write bits in the three lines $J/B_0,K_M,K$. Define
$$
\begin{aligned}
[j,m_v]&=\chi(v)\bar j,\qquad [j,t]=\nu\bar j &&(j\in J,\ \bar j=jB_0),\\
k(hJ)&=[h,t]B_0,\qquad p_v(fJ)=[f,m_v]B_0,\\
b_d(hJ)&=[h,d],\qquad c_d(fJ)=[f,d] &&(h\in H,\ f\in F,\ d\in D).
\end{aligned}
$$
Here $\chi$ is a functional on $V$, $\nu$ a bit, not both zero. Write $s_v=[t,m_v]X_0$, and let $\omega$ be the alternating form on $D/X_0$ obtained by commutation modulo $B_0$. Then
$$
\chi(v)k=b_{s_v},\qquad \nu p_v=c_{s_v},\qquad
p_v(\lambda(d))=k(B_v(d))+\omega(d,s_v). \tag{5}
$$
The maps $p_v$ kill $T/J$. At least one of $k,\omega$ is nonzero.

**Proof.** The maps are well defined by $[J,D]=1$, $[J,P]\le B_0$, $X_0$ abelian, $[H,M]\le K_M$, $[F,N]\le K$. In particular $b,c$ depend only on $dX_0$. The nonzero-action assertion is Lemma 31. The first two equalities follow by conjugating $[h,t]$ by $m_v$ and $[f,m_v]$ by $t$ respectively: the changes to $h,f$ are central, the other argument changes by a member of $D$ in class $s_v$, and $J$ commutes with $D$. The last follows by conjugating $[d,t]$ by $m_v$ modulo $B_0$, where $J$ is central and $X_0$ commutes with $D$. Since $[A,M]\le K_M$, the assertion on $T$ follows. Finally $F/B_0$ is central elementary in $N/B_0$ of dimension three. It is generated by the two values of $[d,t]$ for basis lifts of $D/X_0$ and the images of $k,\omega$, proving the last assertion. $\square$

### Lemma 32q (least witness; short $m=4$, rows 1–6)

These rows are impossible.

**Proof.** Here $s_v=0$ for all $v$. Thus (5) gives $k=p_v=0$ for all $v$: if $\chi\ne0$ start with $k$, otherwise start with the $p_v$ and use spanning. Therefore $\omega\ne0$, and $w=[d,e]$ for basis lifts generates $J/B_0$. We have $[F,D]\ne1$. Indeed if $\nu\ne0$, then $t$ moves $w$ and could not do so if $F$ centralized $D$. Otherwise $\chi\ne0$ and similarly $[H,D]\ne1$. The action of $M$ on $H$ then has order at least four since $D$ acts nontrivially but fixes $J$ and $M$ moves $J$. If $[F,D]=1$, $N$ would act on $F$ through the single operator of $t$ of order at most two, impossible by transport.

Some $u\in D$ has $u^2\in T\setminus J$: the $m_v^2$ are in $J$ since $t^4=1$, $t^2$ centralizes $F$ and $z_vJ=\lambda(s_v)=0$, whereas $M/H$ has exponent four. Thus $T$ centralizes $D$, as $[u^2,D]=1$ by $D'\le J$ elementary central in $D$. For $f\in F\setminus T$ the contraction at $fA$ into $H/K_M$ has image the line $B_0/K_M$, since $p_v=0$ and $[f,D]=K$.

On the $N$ side every vector outside $S$ has contraction rank at least two: modulo $B_0$ the pairing factors through $W/S$ since $k=0$ and $[H,D]\le K_M$. In rows 1–6, $\dim W=5$, $\dim S=2$; thus $\dim\bigwedge^2(W/S)=3=\dim F/B_0$. The map from this exterior square is onto since commutators span, hence bijective; wedging a nonzero vector with a three-space has rank two. All contractions on $S$ have image in $B_0/K$. Thus the plane corresponding to $S$ in $M/A$ contains $fA$, and all its contractions have image in $B_0/K_M$ by the nonzero contraction at $fA$. Modulo $J$ this plane is radical, so lies in $D/A$ by faithfulness of the mixed maps. But a second independent vector is outside $X_0/A=\langle fA\rangle$ and hence pairs with $D$ outside $B_0$ by $\omega\ne0$. This contradiction excludes the rows. $\square$

### Theorem 32r (least witness; short $m=4$ is impossible)

**Proof.** Only row 8 remains. Choose a basis $d,e$ modulo $X_0$ with $e\in X\setminus X_0$. Thus $s_v=\alpha(v)e$ for a nonzero functional $\alpha$ on $V$, $B_v(e)=0$ and $h_v=B_v(d)$ identifies $V$ with $H/J$. Write $w=[d,e]$, $w_0=\omega(d,e)$. Conjugating $w$ by $m_v$ gives
$$
\chi(v)w_0=b_e(h_v),
$$
since $[e,m_v]\in J$ centralizes $D$ and $X_0$ is abelian. If $w_0=1$, each outside $R(G_v)$ contains $K$, an element outside $J$ by pairing $a_v$ with $t$ (use $\lambda$), and $[a_v,d]$ outside $B_0$ by $\omega$. It has order at most eight by the inside line $C_x=X_0$ and $R(G_x)\le J$. Therefore it cannot contain $K_M$, so $b_e=0$ by pairing $a_v$ with $H$. This gives $\chi=0$. If $w_0=0$, we directly have $b_e=0$, and $k\ne0$ by Lemma 32p, giving $\chi=0$ by (5). Thus in both cases $\nu=1$.

In fact $k\ne0$ also for $w_0=1$: the inside $R(G_x)$ has order eight as just seen, and $[H,D]\le K_M$, $\Phi(X_0)=1$, so $[H,t]$ must project outside $B_0$. Using (5) on the inside line now gives $k(h_v)=\alpha(v)$ on every line. On each outside direction $m_v=g_v$: the inverted commutator $[d,g_v]\in H$ is fixed by $g_v$ by elementarity, and its displacements under $m_v$ and $t^2$ are in the disjoint lines $K_M,K$. But the latter displacement is nontrivial by $\nu k(h_v)=1$. Hence the shift cannot occur. On the inside direction $m_x^2\in J$ as in Lemma 32q. Also $e^2\in J$ since $X/H$ is elementary, so necessarily $d^2\in T\setminus J$. Thus $[T,D]=1$ as in Lemma 32q.

Suppose $w_0=0$. On an outside direction (5) gives $p_v(\lambda(d))=1$, $p_v(\lambda(e))=0$, hence $\lambda(e)$ generates $T/J$. Therefore $c_d(\lambda(e))=0$ but $c_e(\lambda(d))=1$ by (5). This is impossible: conjugating $w$ by $t$ equates these two values since $w\in B_0$ is central and $F$ is abelian.

Finally let $w_0=1$. In $N$ the derived group of its intrinsic short subgroup does not centralize $N$, since it contains $w$ moved by $t$. In $M$ this subgroup is generated by $X_0,e,m_y,m_z$ for the two outside directions $y,z$, by the squares just computed. All pairwise commutators of these generators except $[m_y,m_z]$ belong to $J$, central in $M$ since $\chi=0$. The exceptional one centralizes the two involutions by inversion and centralizes $X_0,e$ since $H$ does. It also centralizes $d$: write $q(v,u)=[\widetilde h_v,m_u]$ in $K_M$ for a lift $\widetilde h_v$ of $h_v$. This is bilinear since $J$ centralizes $M$ and products of the chosen lifts differ from the lift of the sum by a member of $\langle e,X_0\rangle$ centralizing $H$ (all are short). Its diagonal vanishes by inversion of $[d,g_v]$ and disjointness of the two displacement lines. Hence $q(y,z)=q(z,y)$. The class-three commutator identity
$$
[[m_y,m_z],d]=[[d,m_y],m_z]\,[[d,m_z],m_y]
$$
now gives triviality (Hall–Witt with central triples of exponent two). Thus the short subgroup's derived group centralizes $M$, contradicting transport. $\square$

### Lemma 32s (least witness; O2a, remaining planes)

In O2a necessarily $m=3$, $I:=K\cap K_M$ is a central line, $H,F$ are abelian, $K_M,K$ elementary central in $M,N$ respectively, and $J$ is elementary. In the long case $I=C$; in the short case $J=KK_M\le Z(D)$.

**Proof.** Lemmas 31, 32n and Theorem 32r give $m=3$. For the short case Lemma 32m gives the two distinct subgroups of order four in $J$, so $|I|=2$ and $J=KK_M$. Both $K/I$ and $K_M/I$ are normal lines and $J/I$ is central elementary. Now $R_2(M),R_2(N)$ of Lemma 10 lie in $I$, as does $R_2(G_v)$ on any inside line since $R(G_v)\le J$. Monotone descent excludes nontriviality on the kernels. This proves the conclusions: central elementary displacements imply abelian derived groups and the two planes commute and centralize $D$.

In the long case $C=K\cap J$ is a central line. We first exclude $C\not\le K_M$. Then $J=C\times K_M$ and $\Phi(J)\le C\cap K_M=1$ (use $J\le H,F$). Also $[J,D]=[H,F]=1$. Since $[J,N],[K,N]\le C$ are central, $T$ centralizes $F$ and $F/T$ cyclic gives $F,H$ abelian. If $[K_M,M]\ne1$, apply the commuting-operator calculation of Lemma 32e with $O=[K_M,M]$ and $\chi$ the nonzero action character on $K_M$. Although $H$ need not be elementary, $K_M$ is, and $[H,M]\not\le O$ since otherwise $M$ would centralize $[H,M]$ and all squares of $H$, hence $K_M$. Thus for some $h$, $[h,u]O$ is the nonzero character $\chi(u)$; in particular $[h,u^2]\ne1$ for $\chi(u)=1$. But $D$ centralizes $K_M$ and every $m_v^2\in F$ centralizes $H$, a contradiction.

Hence $K_M$ centralizes $M$ and $K$ centralizes $N$, both are elementary, and $J$ is central in $P$ since $[K_M,N]\le C\cap K_M=1$. We also have $[H,X]=1$ since $[H,P]\le J$ is central. The paragraph of Lemma 32n proving $[F,X]=1$ applies upstairs without a quotient: $X_0$ is abelian, $T$ is elementary central in $N$, $[T,P]\le C$, the inside $R_2$ has order at most two, and the same difference on $F/J$ has image and kernel $T/J$. Thus $K$ and $T$ are central in $P$. The last index-two argument of Lemma 32n uses only central elementarity of $T$, $J\le T$ and the spanning mixed maps; it gives $|K_M|\le2$, impossible.

Therefore $I=C$ in the long case. Both $R_2$ values on the kernels lie in $C$ since $K_M/C,K/C$ are normal lines. If nontrivial they coincide with $C$ and the kernel isomorphism descends modulo $C$. Here is the checklist for the long line test in Lemma 31. Quotienting by $C\le H\cap F$ preserves $Y,Y_M,D/X_0,H/J,F/J$, hence the two mixed planes and their spanning maps. The $g_v$ remain exterior involutions since $C\le D$, and the shifted squares and all squares in $D$ remain in $T/C$; the latter is the new Frattini intersection since $C\le A\cap F$. Commutators and Frattini subgroups commute with quotient, so the new $R$ values are $K/C,K_M/C$, both of order two. Also $T/C=(J/C)(K/C)$ with trivial intersection. The long line test now contradicts the kernel isomorphism alone. Hence both $R_2$ values vanish. This gives abelian $H,F$ and the asserted central elementary planes. Finally $\Phi(J)\le C$ since $F/J$ is elementary and $\Phi(F)\le K$. If nontrivial then $\Phi(F)=\Phi(H)=C$ by orders and containment, again permitting exactly this impossible kernel comparison modulo $C$. $\square$

### Lemma 32s.1 (least witness; no short row 8)

In O2a with $K\le J$, only rows 1–6 remain.

**Proof.** Assume row 8. The inside direction $x$ has $C_x=X_0$, so $K\le R(G_x)\le J$ by Lemma 1 and the short condition. For each outside direction $v$ there is $a_v\in C_v\setminus X_0$. Then $[a_v,t]\notin J$ by the isomorphism $D/X_0\to F/J$ of Lemma 31 (the kernel computation uses only $\Delta^2U=0$, not centrality of $J$). Thus $R(G_v)$ contains $K$ and a value outside $J$. As $|K|=4$, $|J|=8$, equal orders force $R(G_x)=J$ and $R(G_v)\cap J=K$ on both outside directions. On each of these directions take $h_v\in C_v\cap H$ projecting to the nonzero vector of $I_v\cap S$; this is possible since $F\le C_v$. Then $[h_v,N],h_v^2$ lie in $R(G_v)\cap J=K$. The two classes span $H/J$, so $F$ and these two elements generate $X_0$. Hence $X_0/K$ is central elementary in $N/K$, yielding $R(G_x)=K$ by Lemma 1, a contradiction. $\square$

### Lemma 32s.2 (least witness; O2a must have elementary derived kernels)

Both $F,H$ are elementary, $[H,F]=1$, and $t^4=1$. In the long case, let
$$
 \mathcal D(Y_0)=[Y_0',E_0(Y_0)]\,\Phi(Y_0').
$$
Then either both kernel values are trivial or $\mathcal D(N)=C$ and $\mathcal D(M)$ is a different central line in $K_M$.

**Proof.** First treat the long case. Here $\mathcal D(N)\le C$ since $E_0(N)=\langle D,t^2\rangle$, $[F,D],\Phi(F)\le C$, and $[F,t^2]=1$ by central elementary displacement in $N$. If the two kernel values equal $C$, the kernel isomorphism descends modulo $C$, contrary to the long line test of Lemma 31 with the checklist of Lemma 32s. Thus $\mathcal D(M)\cap C=1$, proving the dichotomy since both rules are characteristic and normal lines in $P$ are central. In particular $[H,F]=1$: this lies in $[F,D]\le C$ and also in $\mathcal D(M)$ as $F/J$ is elementary and $F\le E_0(M)$.

In the short case first consider $|F^2|=4$. Then $F^2=K$, $H^2=K_M$, and $F[2]=H[2]=J$ by orders since both derived groups are abelian and $J$ elementary. Conjugation changes elements of either derived group by elements of $J$, so fixes every square; thus $J=KK_M$ is central in $P$. From $[X_0,P]\le J$ we have $[X_0,X]=1$, so $X_0$ is abelian. By Lemma 32s.1 we are in rows 1–6. If $r=2$, then $C_v=X_0$ for all $v$ and $\Phi(C_v)=KK_M=J$; descent uses the elements killed by two in the abelian derived group on the kernels and the Frattini subgroup of the derived group on the overgroups. If $r=1$, the three $C_v$ are $F\langle h_v\rangle$ with $h_vJ$ the three nonzero vectors of $H/J$. Their square subgroups are $K\langle h_v^2\rangle$. Squaring identifies $H/J$ with $K_M$ and $K_M\cap K$ is a line, giving orders $4,8,8$, impossible.

It remains to exclude $|F^2|=|H^2|=2$ for either length. In the long case this is the only non-elementary possibility since $F^2\le C$. The square lines are distinct: for the long case use $\mathcal D(M)\cap C=1$; for the short case equality would give $F^2=H^2=I$ and $\Phi(X_0)=I$ since $[H,F]\le I$, hence monotone descent by $\Phi$ of the derived group on an inside line. Squaring commutators gives intrinsic scalar forms (the elementary groups $K,K_M$ are killed). The one on $N$ vanishes on $E\times E$ since $D'\le J$ and $J$ is elementary. On $M$ it therefore vanishes on $\ker\ell\times\ker\ell$, with $\ell$ the doubling functional of Lemma 31. It also vanishes on $D\times D$. The same wedge calculation as there gives mixed rank one: the mixed block is nonzero since the $B_v$ span $H/J$ and squaring is a nonzero functional there. Consequently the $[d,m_v]^2$ contribute the line $H^2$ on exactly two directions.

For clarity, calculate the other contributions to $\Phi((L_v^*)')$. Set $a_v=[t,g_v]$, $z_v=[t^2,g_v]=a_v^t a_v$. We have $a_v^2\in J$ since $X/H,X/F$ are elementary; thus $z_v\in F$. In the short case $a_v\in X_0$ and $[X_0,t]\le J$, so $z_v\in J$. All generators $D',[D,t^2],[D,g_v],z_v$ of the normal closure defining $(L_v^*)'$ lie in the abelian $H$, and conjugation changes them by elementary factors in $J$. In particular $[d,g_v]$ has the same square as $[d,m_v]$ since $[D,t^2]\le K\le J$. Thus only the two $H^2$ contributions occur, impossible.

In the long case $X_0$ is abelian by the first paragraph and $T=JK$ elementary. The same generators lie in $X_0$, and conjugation changes them by elementary factors in $T$ since $[X_0,P]\le T$. Again $[d,g_v]$ differs from $[d,m_v]$ by a factor in $T$. The only additional squares are $z_v^2$: modulo $T$, $z_v$ agrees with $[a_v,t]$, depending linearly on $a_v X_0$ since $[X_0,t]\le T$ and $F/T$ is central in $P/T$. The $a_vX_0$ add in $v$ and span at most a line by §1. Thus the $F^2$ contribution occurs on zero or two directions. Since the two square lines are distinct, the sum of the three logarithmic orders is two or four, impossible by isomorphism of $L_v^*$.

We have proved elementarity in both lengths. Then $A=HT$ is elementary since $H$ centralizes $A$ (the displacements $[H,M]\le K_M$ are central elementary in $M$). Consequently $B$ is elementary, so $t^4=1$. For short rows 1–6 we have $m_v^2\in J$ since $z_v\in J$ and $[F,t^2]=1$. Thus some $d^2\in T\setminus J$ for $d\in D$ since $M/H$ has exponent four. This gives $[T,D]=1$ since $D'\le J$ is elementary central in $D$.

For these short rows suppose $[H,F]\ne1$, necessarily $[H,F]=I$. For $h\in H,f\in F,d\in D$, conjugating $[h,d]$ by $t$ and $[f,d]$ by $m_v$ gives
$$
 [h,[d,t]]=[[h,d],t],\qquad [f,[d,m_v]]=[[f,d],m_v].
$$
Indeed $h,f$ change by factors in $J\le Z(D)$ and the original commutators are in $J$. The mixed values span $H/J$, so on some direction $v$ some $[d,m_v]$ does not centralize $F$. By the second identity $M$ acts nontrivially on $K$; this action factors through $V$ and has order two since $I$ is a central line in $K$. On the inactive direction $x$ all $[d,m_x]$ centralize $F$. By the first identity and surjectivity of $dX_0\mapsto[d,t]J$, $[K_M,t]\ne1$ and for each $h\in H$,
$$
 [h,F]=1\quad\Longleftrightarrow\quad [h,D]\le C_{K_M}(t)=I .
$$
On every line $(L_v^*)'\le H$ is generated modulo $J$ by the $[d,g_v]J=[d,m_v]J$ since $z_v\in J$. These inverted commutators are fixed by $g_v$, $[H,t^2]\le I$ since $[H,t]\le J$ and $[J,t]\le I$, and $[J,P]\le I$. Thus $\gamma_3(L_x^*)\le I$. On the direction $v$ chosen above, $h=[d,g_v]$ does not centralize $F$. Then $[h,D]$ contains $I$ and is not contained in $I$, so $\gamma_3(L_v^*)$ has order at least four. This contradicts isomorphism. $\square$

### Theorem 32s.3 (least witness; the short case of O2a is impossible)

**Proof.** By Lemmas 32s–32s.2, $X=X_0$ is elementary and $J=KK_M\le Z(D)$. First we show that $J$ is central in $P$. Conjugating $[h,m_v]$ by $t$ gives
$$
 [[h,m_v],t]=[[h,t],m_v]\qquad(h\in H)
$$
since $m_v$ changes by a factor in $X_0$ centralizing $H$, while $[h,t]\in J$ and $[H,M]\le K_M$ is central in $M$. If $[K_M,t]\ne1$, the earlier two conjugation identities with $[H,F]=1$ give $[H,D]\le I$. Hence some $[h,m_v]$ is outside $I$ because $[H,M]=K_M$. The new identity forces $[J,M]\ne1$. The action on $J=KK_M$ then factors through the order-two action on $K$ with kernel on $K$ equal to $I$. For each of the two acting directions $v$, take $h=[d,g_v]$ for arbitrary $d\in D$. This $h$ is fixed by $g_v$ by inversion, so $[h,m_v]\in I$ since $[H,t^2]\le I$. Therefore $[h,t]$ is fixed by $m_v$ and belongs to $K_M$. The $h$ for these two directions span $H/J$ and $[J,t]\le I$, giving $[H,t]\le K_M$. The new identity now gives $[H,m_v]\le I$ on every direction, a contradiction.

Thus $[J,t]=1$. Each $R(G_v)$ lies between $K$ and $J$; all have the same order. Consequently $[R(G_v),G_v]=[K,m_v]$ since $J=KK_M$ and $K_M$ centralizes $M$. Some direction fixes $K$ by the plane action bound, hence all do. This proves centrality of $J$.

We now use the mixed calculation of Lemma 31, keeping track of the larger target. Here $p\ne0$ on $D$ by the square in $T\setminus J$ in Lemma 32s.2. The subgroups $Z_N,Z_M$ of Lemma 31 are the central parts of the elementary derived groups and contain $J$; again $\rho=1,2$. The mixed rank-one test applies because $[D,t^2]\le K\le J$ and $D'\le J$ give isotropy of $E_0(N)$ modulo $Z_N$. Formula (4) holds with $b_d:H/J\to K_M$ now **plane-valued**: $z_v\in J$ is central, $[H,t^2]=1$ and the inverted commutators are fixed. If $\rho=1$, all $b_d$ factor through the same functional $l$, so (4) vanishes on a direction by $l(B_v(e))=p(e)\mu(m_v)$. Thus all vanish by equal orders and $[H,D]=1$ by spanning. Two independent $m_v$ each centralize an element $[e,m_v]$ outside $Z_M$ by inversion, hence centralize $H$, impossible.

If $\rho=2$, then $Z_M=Z_N=J$ and $B_v(e)=p(e)h_v$ with the $h_v$ running over the three nonzero classes. Choose $d$ with $p(d)=1$ and set $a=d^2\in T\setminus J$. For each $e$ with $p(e)=1$ we have $b_e(h_v)=[e^2,m_v]=[a,m_v]$ since $J$ is central. Thus $b_e=0$ when $p(e)=0$, and (4) on direction $v$ is generated by $b_d(h_v)$. If $b_d$ has rank less than two, it must be zero by equal orders, so $[H,D]=1$. For $u\in E_0(M)$ and $y\in M$, this yields $[[y,u],u]=1$: when $u\notin D$ its class over $v$ gives $[y,u]J$ a multiple of $h_v$ by isotropy of $E_0(M)$ modulo $J$, and $u$ fixes this class's representatives by inversion for $m_v$ and $[H,D]=1$. Transport to $N$ with $y=t,u=d$ gives $[a,t]=1$ by (3), contrary to $[T,D]=1$ and $Z_N=J$.

Finally if $b_d$ is invertible, the values $[a,m_v]$ span $K_M$. Choose $e$ with $[e,t]J=aJ$ by the short isomorphism of planes. If $p(e)=1$, then $[a,t]=[e^2,t]=[[e,t],e]=1$ since $T$ centralizes $D$, again impossible. So $p(e)=0$, $[H,e]=1$ and $[e,m_v]\in J$ for all $v$. Conjugating $[e,t]$ by $m_v$ now gives $[a,m_v]\in K$: $e$ changes by a central factor and $t$ by a member of $X_0=HF$, which commutes with $e$ modulo $K$ and centralizes $[e,t]$. This contradicts $K_M\ne K$. $\square$

### Lemma 32s.4 (least witness; both short-subgroup commutators in long O2a)

In the long case $[F,D]=C$ and $\mathcal D(M)$ is a central line distinct from $C$. Moreover $J$ is noncentral and the three conditions $[J,D]=1$, $[J,M]\le C$ and $[H,D]\le C$ cannot hold simultaneously.

**Proof.** Suppose $[F,D]=1$. Then $[J,D]=1$ and $N$ acts on $F$ through the single nontrivial displacement by $t$, with image $K$. By transport
$$
[h,u]=\ell(u)\lambda(h),\qquad \lambda:H\to K_M\ \text{onto},
$$
where $\ell$ is the doubling functional on $M/A$: indeed $C_N(F)=E_0(N)$. If some $d\in D$ has $\ell(d)=1$ then $\lambda(J)=0$, hence $J$ centralizes $M$. Since $d^2\in T=JK$, we get $[d^2,m_v]\in C$ using $[K,P]\le C$. But $[d^2,m_v]=[[d,m_v],d]=\lambda([d,m_v])$. All $d$ with $\ell(d)=1$ generate $D$, so the resulting $B_v(d)$ span $H/J$, impossible.

Otherwise $\ell$ factors through $V$. For each $v$, $m_v^2\in T$ centralizes $D$, so $[d,m_v]$ is inverted and hence fixed by $m_v$. On the two directions with $\ell(m_v)=1$ this puts all these commutators in $\ker\lambda$. Their classes span $H/J$. Thus $\lambda(J)=K_M$. But $\lambda$ kills $K_M$ since $K_M$ centralizes $M$, and $|J:K_M|=2$, impossible. Hence $[F,D]=C$ and the claimed $\mathcal D(M)$ follows by Lemma 32s.2.

If $J$ is central, $[H,P]\le J$ gives $[H,X]=1$. The $[F,X]$ calculation in Lemma 32n also applies: $X_0$ is elementary by Lemma 32s.2, $T=JK$ is elementary central in $N$ with $J$ of index two, and $[T,P]\le C$ ensures $|R_2(G_v)|\le2$ on the inside line and hence on all lines. The difference on $F/J$ has image and kernel $T/J$ as there. Thus $[F,X]=1$, so conjugating $[F,N]$ by $M$ fixes it pointwise and $T$ is central in $P$. The index-two argument at the end of Lemma 32n, now with zero squares, contradicts $K_M\ne1$.

For the remaining assertion assume all three conditions. The action of $N$ on $F$ has order at most four: $T=JK$ centralizes $D$, so only the displacement of one $f\notin T$ into $C$ matters there; the action of $t$ has order two and commutes with that of $D$ since $F$ is abelian. Again $m_v^2\in T$ centralizes $D$.

In this situation the linear map $v\mapsto b_v$, $b_v(hJ)=[h,m_v]C\in K_M/C$, is nonzero by generation of $K_M$ and $[H,D]\le C$. It kills $B_v(D)$ by inversion as above. It cannot have rank one since the two directions giving its nonzero value have spanning mixed images. Thus it is an isomorphism onto the dual plane. Consequently $C_H(M)\le J$ and $C_M(H)\le D$. But $N$ acts on $F$ with order at most four, and $C_F(N)$ contains $K$ and the kernel on $J$ of commutation with $t$, hence has order at least eight. Transport gives $C_H(M)=J$ and $C_M(H)=D$. Therefore $[J,t]\ne1$ (else $T\le C_F(N)$), and displacement by $t$ has rank two because $[F,t]$ maps onto $K/C$ and contains $[J,t]=C$. Transport gives a lift $m_v$ acting with rank two on $H$, with kernel $J$. But it fixes all $[d,m_v]$, some outside $J$, impossible. $\square$

## 13. The order-four intersection in O5-3

### Lemma 32t (least witness; short projections)

Suppose $|J|=4$ in O5-3 and $K\le J$. Then $F/J$ is elementary, $X/H$ is elementary, $X/X_0$ has rank at most two and
$$
\lambda:D/X_0\longrightarrow F/J,\qquad dX_0\longmapsto[d,t]J
$$
is onto with kernel of order two. With $a_v=[t,g_v]$, the two maps $v\mapsto\lambda(a_v)$ and $v\mapsto a_v^2J\in H/J$ are linear, and
$$
\dim R(G_v)J/J=\mathbf 1_{\lambda(a_v)\ne0}+\mathbf 1_{a_v^2\notin J}. \tag{6}
$$

**Proof.** The first assertion follows from $\Phi(F)\le K$. In $P/X_0$ the group $D/X_0$ is central, and $X/X_0$ is generated by the commutators of $t$ with two exterior lifts in $M$. These commutators have order at most two since $m_v^2\in D$. Thus $a_vX_0$ adds in $v$ and spans $X/X_0$. Also $m_v^2\in X_0\langle t^4\rangle$ by squaring $g_vt^{-2\epsilon_v}$ there. In $Y_M$ we have $2\Delta U=\Delta^2U=0$ since $K\le J$ by Lemma 1. Consequently $\Delta$ kills $2U$, $X_0/H$ and $t^4H$, hence kills $2Y_M$. This gives $2(X/H)=0$. The map $\lambda$ is defined since $[X_0,t]\le J$ and is onto by $\Delta U=X_0/H$, with kernel as asserted by orders. Squaring on $X/X_0$ into $H/J$ is linear since $D'\le J$ and $X_0/J$ is elementary.

Finally $C_v$ is generated by $F,[D,g_v],a_v$, by its image in $Y$. Here $[D,g_v]\le H$ since $[D,t^2]\le K$. Modulo $J$, the generators in $X_0$ square trivially and commute with $N$, and $a_v$ centralizes $D$. Lemma 1 now gives (6) since the two contributions are in the independent summands $F/J,H/J$ of $X_0/J$. $\square$

### Theorem 32u (least witness; the equal layer in O5-3 is impossible)

For $|J|=4$ in O5-3, $K\ne J$.

**Proof.** Otherwise $K_M=K=J$ by Lemma 32 and orders. Every $R(G_v)$ contains $J$ by monotonicity, so (6) is constant. If $a_v\in X_0$ on any line, $R(G_v)=J$ there, hence on every line by equal orders. The same rule $R$ then gives $J\ne1$ on all five groups, so $P/J$ contradicts §1 descent. Thus $X/X_0$ is a plane. By the kernel size, $v\mapsto\lambda(a_v)$ is nonzero. A linear map on a plane is nonzero on zero, two or three directions. The two counts in (6) sum to a multiple of three, so the first count is three and the second is zero or three. The latter cannot be three since that would give $Q\le2Z$ by $a_v^2F$ spanning $Q$, contrary to $\pi Q=S\ne0$. Thus $\lambda$ restricts to an isomorphism on $X/X_0$, and $R_v:=R(G_v)$ are precisely the three subgroups of $F$ over the three lines of $F/J$.

If $J$ were cyclic, $J^2=H^2=F^2$ by the two abelian types in Lemma 32, and $J\le R_v\le F$ gives $R_v^2=J^2$ too. The rules $Y_0\mapsto(Y_0')^2$ on the kernels and $Y_0\mapsto R(Y_0)^2$ on the overgroups commute with every isomorphism since commutators and squares do. Thus §1 descent applies to this same nontrivial line in $D$. If $J$ is elementary and $F$ non-elementary then the square map on $F/J$ has rank one. Thus exactly two of the $R_v$ have nontrivial square subgroup, impossible. Hence $F,H$ are elementary.

If $[J,N]\ne1$, then $[J,N]=[J,M]$ is the same line $O$ by transport of $K,K_M$ and the order-two image of $P$ on $J$ (a 2-subgroup of $\operatorname{GL}_2(2)$). The equal-order groups $[R_v,G_v]$ lie between $O$ and $J$. If they equal $O$ there is descent, and if they equal $J$ one more commutator gives $O$ and again descent. Therefore $J$ is central in $P$. In particular $[X_0,P]\le J$ implies $[X_0,X]=1$.

Since $\lambda$ is bijective on $X/X_0$, $D/X_0$ is the direct sum of this plane and $\ker\lambda$. Choose $c$ representing the latter nonzero class. Put $f_v=[a_v,t]$. Conjugating the central commutator $[a_v,c]\in J$ by $t$ shows $[f_v,c]=1$: $c$ changes by a member of $F$ which centralizes $a_v$ and $f_v$. These $f_v$ generate $F$ modulo $J$, so $[F,D]=1$. The $N$-action on $F$ is thus generated by $t$, with $[F,t]=K=J$, and the map $F/J\to J$ given by $t$ is bijective. By transport the action of $M$ on $H$ has order two and any acting element induces a bijective displacement $H/J\to J$.

Each $m_v$ centralizes $H$: there is some $[d,g_v]\in H\setminus J$ by faithfulness on $E$, this commutator is inverted and thus fixed by $g_v$, and $t^2$ centralizes $H$. Therefore $c$ must act on $H$ since $X$ centralizes it. For $a\in X$, conjugating the central $[a,c]$ by $m_v$ gives $[[a,m_v],c]=1$ because $[c,m_v]\in H$ centralizes $X$. Thus $[X,M]\le J$ (use also $[X,D]\le J$). It follows that $[c,m_v]J$ is nonzero for every $v$ by faithfulness, and adds in $v$ by $D'\le J$ and the fixed $H/J$. Consequently
$$
[c^2,m_v]=[[c,m_v],c]
$$
spans $J$. But $c^2\in X_0$, and the $m_v$ centralize $H$ and move $F$ by at most a common line: conjugating $f_u=[a_u,t]$ by $m_v$ changes it by $[a_u,[t,m_v]]$, since $[a_u,m_v]\in J$ is central and $f_u$ commutes with $X$. These last values are in the image of the alternating pairing of $X/X_0$ into $J$, of dimension at most one. This contradiction proves the theorem. $\square$

### Lemma 32v (least witness; the rank-four O5-3 projection)

Suppose $|J|=4$, $n=4$ in O5-3. Then the action is a plane, $Z=C_8\times C_2^2$, $Q$ maps bijectively to $S$, and $D/X_0$ is cyclic of order eight. The only possible $Y$ are $C_{16}\times C_2^3$ and $C_8\times C_4\times C_2^2$.

**Proof.** By Lemma 32 the fixed $Q$ is elementary of order four. The rank-four split of §1 on $W$ applies: the classification of the matrices used only that $E$ is a hyperplane, faithfulness there, $\dim L\ge2$ and equal positive ranks, not the identification $Z=E$ used elsewhere. Write $a_v=\eta_v(tF)$. In $P/X_0$ the image of $D$ is central, so the classes $a_v+Q$ add and have order at most two. Hence $|X/F|\le16<|Z|$.

First exclude $Z=C_4\times C_2^3$ (the mixed projection). Then $Y[2]=Z[2]$ by orders, so there are no involutions in $N\setminus D$, hence none in $M\setminus D$. All three lifts are shifted. Modulo $F\Phi(D)$, each $m_v^2$ equals $t^{-4}$ since the correction $2a_v$ lies in $2Z$. Their product $m_xm_ym_{x+y}$ lies in $D$, and modulo $X_0\Phi(D)$ its square is the product of the three squares since $M/H$ is abelian. Thus $4tF\in Q+2Z$ in additive notation. Now $Z\cap2Y=\langle4tF,2Z\rangle$ since $Y/Z$ is cyclic of order four, and has order four by $|2Y|=8$. As $|2Z|=2$, the plane case is impossible: there $Q\cap2Y=0$. If $Y=C_{16}\times C_2^3$, $tF$ has order sixteen and $Q+2Z$ is elementary, also impossible. The type $C_4^3\times C_2$ has no such $Z$ (its order-four quotient splits off). For $Y=C_8\times C_4\times C_2^2$ in the regular case, $\pi(X/F)=E$ implies $Z=X/F+2Z$ by the fourth-power inclusion. Since $X<D$, $X/F$ misses the nonzero double in $2Z$, hence is elementary. But $\pi(Y[2])$ has dimension only two, not three.

The other projections in the order table (`r12_no/draft_2.md`, §6) are $C_4^2\times C_2$ and $C_8\times C_2^2$. Here $Z\cap2Y=2Z$ by orders, so the regular action would give $X/F+2Z=Z$ and hence $X=D$ by Frattini generation, impossible. In the plane case $Q\cap2Y=0$, so $\pi(Z[2])$ must have dimension at least two, ruling out $C_4^2\times C_2$. In $C_8\times C_2^2$, the plane $Q$ thus complements a cyclic factor of order eight (its unique involution is in $2Z$). This gives the assertions. $\square$

### Lemma 32w (least witness; rank-four cyclic side)

In Lemma 32v choose $d\in D$ generating $D/X_0$, put $f=[d,t]$, $T=A\cap F$. Then
$$
 X\le X_*:=X_0\langle d^4\rangle,\quad [H,P]\le J,\quad
 T=JK,\quad |T:J|=|K:C|=2,\quad D/A=\langle dA,fA\rangle.
$$
The map $v\mapsto [d,m_v]J$ is an isomorphism onto $H/J$, some $C_v\le X_0$, and $F/J$ is elementary.

**Proof.** As $2a_v=-\eta_v^2(tF)\in Q\cap2Y=0$, $X/F\le Z[2]$. This gives the bound on $X$ and an inside direction by linearity of $v\mapsto a_v+Q$. Since $Q$ is fixed, $[H,P]\le J$, $K_M\le J$. The generator $dB$ represents the nonzero class of $E/S$, so faithfulness gives the stated isomorphism. Thus $m=2$ or $3$. Write $Q_M=\Delta U=X_0/H$. Its order is four and its image modulo doubles has rank one, as does $\Delta Y_M$ by Lemma 1. Hence $Q_M\cap 2Y_M$ is a line and $\Delta^2U$ is contained in it by nilpotence modulo doubles. Also $2Q_M$ lies in this line. Together they generate it: otherwise $U=\langle dH,Q_M\rangle$ would have cyclic difference image generated by $\Delta(dH)$ and this image would be elementary of order four. Lemma 1 gives $T=JK$ and $|K:C|=2$. The same generation of $U$ shows $fH=\Delta(dH)$ generates $Q_M$ modulo this line. Since $A/H=2Y_M$ contains the line and has order eight, $D/A$ has order four and is generated by $dA,fA$.

If $Y=C_{16}\times C_2^3$, take any involution outside $M$ (one exists by counts and the exterior involutions) and write it $u t^2$ with $u\in M$. Squaring gives $t^4H=-(1+\tau^2)(uH)\in2Y_M$ by the nilpotent rank-one difference modulo doubles. Since $t^8F$ is nonzero in $2Y$ it is outside $Q$, so $t^8H\notin Q_M$. But $Q_M\cap2Y_M$ contains the unique involution of the cyclic group $2Y_M$ of order eight. Hence $t^4H$ generates $2Y_M$, which $\tau$ therefore fixes pointwise. This gives $2Q_M=0$.

For $Y=C_8\times C_4\times C_2^2$, suppose $Q_M$ cyclic. Then $U=\langle dH\rangle\oplus Q_M$ by the exponent and quotient order, so $2U=2Y_M$ by orders. As $fH$ generates $Q_M$, the class $fA$ cannot be represented by an element of $Y_M[2]$ even after adding doubles. On the $N$ side $\pi(Y[2])=S$ since $\pi Q=S$ already has dimension two. We show transport must take $fA$ into $S$.

If $m=2$, $K_M=J$, so $fA$ belongs to the common radical of the full pairing on $M/A$ since $[F,M]\le J$. On $N$ the scalar projection to $F/T$ has radical precisely $S$: it kills $H$ and pairs $d,t$ nontrivially. If $m=3$, then $C=1$ and $F^2=K$ is a line outside $J$ since $F/J$ is cyclic. Thus $J$ is elementary. Squaring commutators gives corresponding scalar forms since the two $R$ values are lines. In $M$ this form kills $fA$ by $[F,M]\le J$. In $N$ it has radical $S$ because $T=JK$ is elementary of index two in the abelian $F$ and $f\notin T$. Either way this contradicts the intrinsic short-vector condition. Thus $Q_M\simeq F/J$ is elementary. $\square$

### Theorem 32x (least witness; rank four is impossible in O5-3)

**Proof.** Under Lemma 32w we have $[F,D],[J,N],\Phi(F)\le C$ and $K/C$ a normal line. We first show $T$ central elementary. If $m=3$, $C=1$, so $H,F$ are elementary and $J$ centralizes $N$. Also $H$ centralizes $X_*$ since $[H,F]=1$ and $[H,d]\le K_M$ is a central line or trivial. The commutators $[H,d],[H,t]$ generate $J$ since modulo $K$ these and $f$ span $F/K$, with $f$ outside $T$. Conjugation by $M$ fixes them: it changes $H$ by $J$ central in $N$ and $d,t$ by elements of $X_*$ centralizing $H$. Thus $T=JK$ is central elementary.

If $m=2$, $K_M=J$ and $C$ is a central line. Now $T/C$ is central elementary since $J/C,K/C$ are normal lines. On an inside direction $R(G_v)\le T$ by Lemma 1 and $X_0/T$ elementary. Consequently the monotone $R_2$ of Lemma 10 takes values in $C$ on this group and both kernels; a nontrivial kernel value gives descent. Thus $J,K$ are elementary central in $M,N$ respectively. Here is the centralization step with $d$ of possibly higher order. Since $F/J$ is elementary, $[d^2,t]=f^2[f,d]\in C$. Also $[d^2,X_*]=1$ by $[H,d]\le J$ and $[F,d]\le C$. For $u\in M$, $[d^2,u]\in J$ is fixed by $t$ since $d^2$ changes by a central factor and $u$ by a factor in $X_*$ centralizing $d^2,J$. For $h=[d,u]$ this commutator is $h^2[h,d]$; $h^2$ is fixed by $t$ as $H$ is abelian and $J$ elementary. Thus $[H,d]$ is fixed by $t$ by spanning modulo $J$. Conjugating $[h,d]$ by $t$ then gives $[h,f]=1$ for all $h\in H$ since $J$ centralizes $M$. As $T=JK$ centralizes $H$, this gives $[H,X_*]=1$. Hence $t$ fixes $[H,M]$ and $\Phi(H)$ pointwise and $J$ is central in $P$. Likewise $[F,X_*]=1$ since $[F,d]\le C$, so $M$ fixes $[F,N]$ and $\Phi(F)$ since $F$ changes by central involutions of $J$ and $N$ by elements of $X_*$. This proves the claim.

As $T$ has index two in $F$, $\Omega_1(Z(N)\cap F)=T$ by $K\ne1$. Transport gives a hyperplane in $H$ containing $J$ and a nonzero functional $l$ on $H/J$ with
$$
 h^2=l(hJ)s,\qquad [h,u]=l(hJ)b(u)\quad (u\in M)
$$
additively in $J$, with $b$ additive. Put $a=b(d)$ and $h_v=[d,m_v]J$. For the two independent directions with $l(h_v)=1$, inversion of $[d,g_v]$ gives $b(m_v)=s$ since the shift contributes only central involutions from $K$ and $t^2$ centralizes $H$. Hence $K_M=\langle a,s\rangle$ since $X_0$ centralizes $H$. For $m=3$ we have $s=0$, $a\ne0$, $[f,d]=f^2=1$. For $m=2$ the vectors $a,s$ are independent. The action of $M$ on $H$ has order four, hence so does that of $N$ on $F$. As $T$ is central and $F=\langle f,T\rangle$, we must have $[f,d]\ne1$: otherwise $D$ centralizes $F$ and $t$ acts with order at most two. Thus $[f,d]=f^2$ since both are nonzero in $C$ (use $s\ne0$ and transport for the square). In either case $d^2$ centralizes $N$ and $s+a\ne0$.

Now $Z(N)\le D$: commuting with $d$ rules out odd $t$-coordinate modulo $T$ because $f\notin T$, and excludes coordinate two modulo $J$ since $[d,t^2]=f^2[f,t]\notin J$ by $\Delta^2U=\langle\Delta(fH)\rangle\ne0$. Here $D'\le J$. Commuting with $t$ first modulo $T$ forces even $d$-coordinate in $D/X_0$. Removing powers of $d^2$, any central element is therefore $hf^i z$ with $h\in H$, $z\in T$, $i=0,1$. Since $[f,t]\notin J$ while $[H,t]\le J$, we have $i=0$, and $[h,d]=1$ forces $l(hJ)=0$. Thus all factors except possibly $d^2$ centralize $M$. But
$$
 [d^2,m_v]=l(h_v)(s+a)
$$
is trivial on exactly one direction. Hence precisely one $m_v$ fixes all of $Z(N)$, contradicting equal centre orders since $C_P(N)=Z(N)$ and $Z(G_v)=Z(N)^{m_v}$. $\square$

### Lemma 32y (least witness; noninjective rank-five projection)

Suppose $|J|=4$ in O5-3, $n=5$ and $\dim S=1$. Then $Y=C_4^2\times C_2^3$ and $K\not\le J$.

**Proof.** Here $Z\cap2Y$ has order two since $Y/Z=C_4$, and equals $Q\cap2Y$. Thus $2Z\le Q$ and $D/X_0$ is elementary of dimension three. Also $\Delta U=2Y_M$ by Lemma 1 and orders, so $A=X_0$. All $\delta_v E=S$, and $r=2$ by $\dim L\ge2$. Write $a_v=[t,g_v]$. The $a_vB$ add modulo $S$ since $\eta_v Z\le Q$, and none is in $S$; they therefore span a plane modulo $S$. The map $D/X_0\to E/S$ is an isomorphism by orders. In particular $a_vX_0$ run over a plane's three nonzero vectors.

The mixed maps $B_v:D/X_0\to H/J$ given by $[d,m_v]J$ are defined since $[H,P],[F,M]\le J$. They add in $v$ and identify with $\eta_v Z$ as maps on $Z/Q$ into $Q$. Their ranks are equal: $|\eta_vY|=2|\eta_v Z|$ since $a_vF\notin Q$ and $2a_vF=-\eta_v(a_vF)\in\eta_v Z$ in additive notation. Projection to $S$ yields two independent functionals for two basis directions by faithfulness. Thus if the maps have rank one they have a common image line (otherwise their sum has rank two). Any nonzero scalar on $H/J$ gives a mixed block of rank two unless it kills this common image, in which case it gives the zero block. Indeed, in the surjective case the scalar compositions are nonzero on all three directions. The resulting scalar form on $M/A$ has rank four for a rank-two block, since $D/A$ is isotropic, and rank two for a zero block since commutators span. In the latter case the radical is exactly $D/A$.

If $Y=C_8\times C_2^4$, then $F/J\simeq\Delta U$ is cyclic of order four. Hence $F$ is non-elementary, $J$ is elementary and $F^2$ lies outside $J$. Squaring commutators gives corresponding nonzero scalar forms on the kernels: $K_M\le J$ is elementary and so is $K$. On $N$ the form vanishes on $E\times E$ and thus has rank two with radical in $E$. On $M$ it factors through $H/J$ and so its radical is $D/A$ by the preceding calculation. But $E=\pi(Y[2])$ for this type: the cyclic quotient map onto $C_4$ takes an order-eight generator to an odd residue and all other generators to even residues. Thus transport forces every element of $U$ to have order at most four, since $2Y_M$ has exponent four. The difference of an element of order at most four and its image under $\tau$ has order at most two: the order-four elements all have the same double. This contradicts $|\Delta U|=4$ cyclic.

It remains to exclude $K\le J$ in the other type. By Theorem 32u, $m=3$ and $K,K_M$ are lines. The two-dimensional scalar subspace through $F/J$ on $N$ consists of forms vanishing on $E\times E$. Transport to $M$ gives a plane of forms vanishing on a common hyperplane $E'$. Its intersection with the plane through $H/J$ is nonzero since the total dimension is three. A common nonzero form has rank two, hence radical $D/A$ as above; therefore $D/A\le E'$, since an isotropic hyperplane for a rank-two alternating form contains its radical. The two planes are distinct since the latter contains rank-four forms. They span the full space, giving $D'\le K_M$. If $D'\le K$ then all forms on $N$ vanish on $E\times E$, contradicting rank four. Thus $D'=K_M\ne K$, $J=KK_M$ is central elementary, and $[F,D]\le K\cap K_M=1$.

The alternating commutator form $c$ on $E$ into $D'=K_M$ is now defined since $[F,D]=1$ and $D'$ is central elementary. More explicitly, $D/(B\cap D)=E$ and $(B\cap D)/F=2Z$: here $Z=C_4\times C_2^3$ since a cyclic quotient of order four splits off in exponent four. Thus $B\cap D=F D^2$. This nonzero form is preserved by the three directions. They act on $E$ by transvections with common image $S$ and two independent defining functionals. For $s$ spanning $S$, invariance gives $c(s,-)=0$: this functional must vanish on each defining kernel by pairing a moved vector with a fixed one. So $c$ descends to a nonzero alternating form on $D/X_0\simeq E/S$, with a one-dimensional radical.

Consequently $[a_v,D]=K_M$ for at least two directions. Also $\lambda(a_v)\ne0$ for at least two by Lemma 32t. On an overlapping direction $R(G_v)$ contains both $K,K_M$ and $f_v=[a_v,t]$ outside $J$. Since $2Z\le Q$ and the $B_v$ have common image line projecting nontrivially to $S$, $2a_vF\in\eta_v Z\cap 2Z=0$. Also $X/H$ is elementary by Lemma 32t. Hence $a_v^2\in J$ on every direction. Formula (6) now bounds $|R(G_v)|$ by eight. Equality everywhere forces the $\lambda(a_v)$ to run over all three nonzero classes and $R(G_v)=J\langle f_v\rangle$. If $F$ is non-elementary, precisely two of these groups have nontrivial squares. Thus $F$ is elementary.

Finally $g_v$ inverts $a_v$ and sends $t$ to $ta_v$, so inverts $f_v$ since $[f_v,a_v]=1$. Thus it fixes $f_v$. As $J$ is central and $[F,D]=1$, we get $[R(G_v),G_v]=\langle[f_v,t]\rangle$. But $[F,t]=K$ is a line and the map $F/J\to K$ is linear, so exactly two of these subgroups are nontrivial. This proves the lemma. $\square$

## 14. Screens, limitations and exact remaining case split

All GAP files are in this directory with same-stem `.out` logs. Use GAP 4.16.1 and `gap -q -b FILE.g` with SmallGroups available. The scripts check **local hypotheses**, not whole witnesses. In particular none is an exhaustive search of order 8192. The only new computer-assisted proof input is the small automorphism enumeration in Lemma 4. The earlier lift enumeration used for O3 is identified in §1. No other screen is a substitute for the proof.

| Screens | Proof steps tested |
|---|---|
| `local.g` | Split involution, commutator, symmetry, centralizer and square identities throughout. 962 groups through part of order 128 before the 145-second internal cutoff; the printed 256 row repeats the cumulative counts without any new groups. |
| `modules.g` | Cyclic difference images and norm restrictions in Lemmas 2, 7 and 16, including 3,328 and 896 generator tests for the two plane types. |
| `aut.g` | Lemmas 4 and 6: complete Sylow subgroup-conjugacy-class enumeration for the three nonabelian groups. |
| `forms.g`, `layers.g` | Lemmas 2–18: binary pencils, cross-block and contraction ranks, alternating and transvection tests, shifted lifts, rank-one central action, radical corrections and tensor additivity. |
| `order64.g` | Lemmas 12–21: centre and square rank patterns, the three-hyperplane cover, the order-eight fixed-functional tests. |
| `smallJ.g`, `row7.g` | Lemmas 23–30: order-128 abelian projection data, 147 moving ordered pairs of 3-dimensional actions, annihilators, short lifts and the eight rank-four scalar patterns of the fixed row-7 table. |
| `last.g`, `frontier.g` | Lemmas 28–32: long-coordinate, fourth-power, line-action and coset tests; 9,728 norm-coordinate checks and the cyclic-inversion obstruction. |
| `moving.g` | Lemmas 32a–32c and Theorem 32d: 5,814 shifted squares, 29,200 square identities, 33,520 conjugation tests and 42 cyclic-action checks in order-64 groups; local fixed-functionals, three-line counts, centre intersections and 1,032 common-image tests. |
| `planes.g` | Lemmas 32e–32g and Theorem 32h: 300 commuting moving-plane models, 96 torsion lifts, regular table, three-line cover and overlap checks, 8,316 triple and 14,784 double identities in order-64 groups. |
| `fixed.g` | Lemmas 32i–32k and Theorem 32l: 63 cyclic and 560 elementary-quotient short-space checks, both rank-six mixed positions, 33,456 independent-functionals checks and local derived and square identities on groups of order 64. |
| `long.g` | Lemmas 32m–32n: alternating, generation, inversion and character tests, 4,212 commutator powers, 470 Frattini calculations, 288 outside-direction and 432 common-radical checks. |
| `short.g`, `planes.g` | Lemmas 32o–32q, Theorem 32r and Lemma 32s: square-line counts, exterior-square ranks, row-8 characters, 27,432 central triple and 210,150 fixed-commutator checks, 630 plane pairs, 1,260 complementary configurations, 43 second-layer quotient tests and the moving-plane check of Lemma 32e. |
| `equal.g`, `smallJ.g` | Lemma 32t and Theorem 32u: 240 rank profiles, 225 action pairs, 42 abelian covers, 4,572 squared commutators, 27,432 central triple tests, 147 plane configurations, and the earlier order-128 projection checks. |
| `revision.g` | §1 and Lemmas 16–21, 30–31: 122 normalized O2 pairs, 2,048 scalar rows of (2) with eight square refinements each, 15/210/2,520/20,160 spanning pairs in dimensions $m=2,3,4,5$, and 108 nonzero mixed wedge cases. |
| `residual.g` | Lemmas 32s.1–32s.2 and Theorem 32s.3: 256 inside-span checks, 18 rank-two square tests, 12 contribution counts, eight abelian sections, 329,625 conjugations, 833 shifts, 1,728 acting-direction, 96 third-layer rank and 4,572 diagonal tests. |
| `longplane.g`, `long.g` | Lemma 32s.4: 18 dual-plane models, 1,728 cyclic spans, 352 cyclic image tests, 388,722 shifted checks and the earlier order-64 power tests. |
| `rankfour.g`, `modules.g`, `residual.g` | Lemmas 32v–32w and Theorem 32x: order-128 abelian sections and cyclic-side classes, 192 mixed fourth powers, 4,864 elementary-image generators and 8,192 cyclic short-vector tests, 27 centre profiles; the shifted and conjugation tests above. The cyclic-side class counts are local tests, not coupled witness counts. |
| `projection.g` | Lemma 32y: 3,528 scalar mixed blocks, 294 overlapping-direction and 294 common-radical checks, 16 cyclic short hyperplanes, 15 small-exponent positions, 105 plane/functional flags, and 22,592 double inversions in groups of order 64. |

For the O2 screen take $E$ spanned by the first four of five basis vectors. The first difference has image spanned by the first $r$ vectors. Its preimages can be chosen in $E$ if its restriction has full rank, or with exactly the first preimage outside $E$ otherwise: choose a basis of the restricted image, extend to the full image and lift, then complete using kernel vectors. Rank one with zero restriction is excluded by faithfulness. Thus the three source lists in `revision.g` suffice. Commutativity determines the second operator on the first image from its freely tested rows on a complement. The total counts are after the equal-rank, nonzero-restriction and $\dim L\ge2$ filters; they are not orbit counts. The table test ranges over all ten scalar coefficients, hence tests each coordinate independently of $m$. The initial unguarded wedge test failed: the wedge of the two exterior coordinate functionals has **zero** mixed block. Lemma 31 uses the additional nonzero mixed-image hypothesis from spanning; the revised check tests this distinction. The verifier's separate `verify/vlemmas.out` reports no failures through order 128 (the last row for 256 reached ID zero, so supplies no further evidence).

A failed weakening in the local checks was to infer the index-two centralizer character from $|[K,P]|=2$ alone (`SmallGroup(128,71)` was encountered). The condition $[K:K\cap Z(P)]=2$ is also imposed in the corrected test; in Lemma 11 the corresponding subgroup $J$ actually contains a central subgroup of index two. No inference is drawn from the unguarded version.

### Corollary 33 (least witness; remaining cases at 8192)

Conditional on the earlier lower bound and other inputs in §1, the following are the remaining **necessary alternatives**, not assertions of realizability. The row labels refer to r11 Lemma 2 and its proof, not the incorrect r12 criterion. In every row retain $d(F)\ge3$, the common hypotheses of §1, the elementary-centre constraints of `cosci/c2/test2/report.md` H2.3–H2.5, the non-escaping $d=1$ condition of `cosci/c3/test1/report.md` H5 where applicable, and the second-centre containment of `cosci/c3/test3/report.md` H8.3.

| case | remaining data |
|---|---|
| O2a | **Long only**, rows 1–6 or 8. $Y=C_4\times C_2^4$, $H,F$ elementary of order 32, $[H,F]=1$, $t^4=1$, $\lvert J\rvert=8$, $m=3$. The elementary planes $K_M,K$ central in their respective kernels meet in a line $I=C$, $JK=T$. Here $J$ is noncentral, $[F,D]=\mathcal D(N)=C\ne\mathcal D(M)$, both rules give lines, and the simultaneous conditions excluded in Lemma 32s.4 are forbidden. |
| O5-3, $\lvert J\rvert=4$ | $F=C_4\times C_2^2$ or $C_2^4$; $Q$ a fixed elementary plane. Either $m=2$, $K_M=J\ne K$, or $m=3$. The remaining $Y$ are $C_4\times C_2^5$, $C_4^2\times C_2^3$, $C_8\times C_2^4$. Retain $\pi Q=S$; $\dim S=2$ except possibly for $C_4^2\times C_2^3$ with $K\not\le J$. |

**Proof.** Use the corrected r12 table and O5-2 exclusion, Theorems 3, 6, 15, 22, 29a, 32d, 32h, 32l and 32u, Lemmas 30–32, 32s–32s.2, 32s.4 and 32y, and Theorems 32s.3 and 32x. $\square$

The open steps are to control the remaining $J$ layers in O2a (especially the extra commutator of two lifts of $D/X_0$), and to exclude abelian derived groups with $|J|=4$ in O5-3. No argument here proves $|P|\ge16384$, nor is a witness produced.

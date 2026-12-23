# MO 163306, round 11 NO — excluding order 4096

**Partial disproof.** Let $P$ be a finite 2-group with isomorphic normal subgroups $M,N$ such that $P/M\simeq C_4$ and $P/N\simeq C_2^2$. If the three groups strictly between $N$ and $P$ are isomorphic, call this a witness. Building on the earlier reductions, we prove that every witness has **$|P|\ge8192$**. This does not decide existence at arbitrary order.

The proof is theoretical. In this revision Lemma 2 and §5 derive the required action cases directly, so Table 2 of `r10_no/draft_2.md` supplies convenient row labels, not a required enumeration. We include the arguments from `r10_no/review_2.md` I–IV in the form needed here, treating the two ranks together whenever possible. We do not use its §V as a black box, the incorrect parenthesis in round-10 Corollary 7a(c), or an enumeration of groups of order 1024.

There are three main points. In the common-plane cases one should compare the action of a kernel on its own derived subgroup, including the squares in that subgroup. In the short cyclic-action case a useful characteristic subgroup of each overgroup is the inverse image of the involutions (including the identity) in its abelianization. In the regular case one can retain the extra trivial summand of the module and track its commutator values.

## 1. Inputs and notation

Assume an order-4096 witness. All spaces are over $\mathbb F_2$. Paths to earlier rounds are relative to `aletheia`. We use the following results:

* Round 1 NO Theorem 4, round 9 NO Theorems 12 and 16 and the size reduction there: this is a minimum witness, $P=MN$, $D=M\cap N$, $P/D=C_4\times V$, $V=M/D=P/N=C_2^2$, $N/D=\langle tD\rangle=C_4$. Write
  $H=M'$, $F=N'$, $J=H\cap F$, $X=P'$, $X_0=HF$, $A=\Phi(M)$, $B=\Phi(N)$. We have $|H|=|F|=16$, $d(F)\ge3$, $M\simeq N$. We need only the round 4 NO review's exclusion of class-at-most-two kernels with elementary derived group, not the stronger c1/test1 H4.4.
* Round 9 NO Lemmas 1 and 3 and Proposition 3a: for $0\ne v\in V$ write $G_v$ for the inverse image in $P$ of $\langle v\rangle\le P/N$. There is an involution $g_v\in G_v\setminus N$; $g_v=m_v t^{2\epsilon_v}$ with $m_v\in M$, $\epsilon_v=0,1$. Put $W=N/B$, $E=DB/B$, $\delta_v=v-1$ on $W$, $I_v=\delta_v W$, $S=\sum\delta_v E$, $L=\sum I_v$. Then $E$ is a hyperplane, $0\ne S=HB/B=AB/B$, $L=XB/B$ (our $L$ is the space called $L/B$ there). We also use the rank formulas of Proposition 3a.
* Round 10 NO Theorem 8 (`r10_no/draft_2.md`, §5; `r10_no/review_2.md`, independent proof check, Theorem 8 A–D) excludes $C_8\times C_2^3$. In that proof one needs only $|F/J|=4$ until A5 proves the type; in A6, $2U=2Y_M$ because $U\simeq C_8\times C_2$ contains an element of order eight and $|2Y_M|=4$. Thus $Y=N/F$ has type $C_4\times C_2^4$ or $C_4^2\times C_2^2$ by the round-9 order and generator bounds and the quotient $N/D=C_4$.

Write $Z_0=D/F$, $\pi:Y\to W$, $\sigma_v$ for conjugation on $Y$ by $m_v$ (equivalently $g_v$), and $C_v=G_v'$. Then $Y=\langle tF\rangle\oplus Z_0$ since $tF$ has order four. The identities
$$
C_v/F=(\sigma_v-1)Y,\qquad
Q:=X_0/F\ \supseteq\ \sum_v(\sigma_v-1)Z_0,\qquad
X/F=Q+\sum_v(\sigma_v-1)Y
$$
follow from the abelian normal subgroup $N/F$ with cyclic quotient in $G_v/F$, $[D,M]\le H$, and $P'=HF[M,N]$. The three images $C_v/F$ have equal orders. They project onto $I_v$, while $Q$ projects onto $S$ and $X/F$ onto $L$. In the first type, $Z_0$ is elementary of order 16 and $\pi$ identifies it with $E$; hence $X/F=L$, $X_0/F=S$, $C_v/F=I_v$. Also $A\le X_0$ since $AB/B=S$ and $A\le D$.

Use $[a,b]=a^{-1}b^{-1}ab$. Put
$$
R(Y_0)=[Y_0',Y_0]\Phi(Y_0'),\qquad K=R(N),\qquad K_M=R(M).
$$
Thus $|K|=|K_M|>1$. In the abelian group $Y_M=M/H$ put $U=D/H$ and $\Delta=\tau-1$, $\tau$ conjugation by $t$. As in round 10 NO Lemma 4, $\Delta Y_M=X/H$, $\Delta U=X_0/H\simeq F/J$. We use the elementary identities
$$
D'\le J,\qquad [F,M]\le J,\qquad [H,N]\le J,\qquad
KH/H=\Delta^2 U+2\Delta U.
$$
Indeed $F,H\le D$, and modulo $H$ the subgroup $D$ is abelian while $F$ has image $\Delta U$. In particular $|\Delta U|=|F/J|=|H/J|=|Q|$, an equality of orders, **not** an identification of quotient types. We use
$$
\dim L=1+\operatorname{rank}(\Delta\text{ on }Y_M/2Y_M),\qquad
\dim S=1+\operatorname{rank}(\Delta:U/2Y_M\to Y_M/2Y_M)
$$
from round 9 Proposition 3a; $2Y_M=A/H\le U$ since $M/D$ is elementary. Here $\tau^4=1$ since $t^4\in D$, so the induced difference modulo doubles is nilpotent. The three $\delta_v$ have equal positive rank and $\dim L\ge2$ by round 9 Lemma 3. The action on $E$ is faithful (also `cosci/c2/test2`, H2.5): if one difference killed $E$ the rank would be one. In rank one all three image lines are invariant and thus fixed, so the differences add. Two independent image lines require the two maps to have the same kernel for their sum to have rank one. This common kernel cannot be $E$ since $S\ne0$.

Throughout, a normal subgroup of order two is central, and $|\Phi(F)|=|\Phi(H)|\le2$ by the generator bound. We write $Y_0^2$ for the subgroup generated by squares. We use $[a^2,b]=[a,b]^a[a,b]$ and $[a,b^2]=[a,b][a,b]^b$; in expressions with commuting factors these become $[a,b]^2[[a,b],a]$ and $[a,b]^2[[a,b],b]$ respectively.

### Lemma 1 (descent and the commutator layer)

If the same nontrivial subgroup of $D$ is given by an isomorphism-invariant rule on both kernels and by a possibly different such rule on all three overgroups, there is a contradiction. Moreover $R$ is monotone on subgroups. For $C_v=G_v'$,
$$
R(G_v)=[C_v,N]\Phi(C_v).
$$
The alternating pairing on $Y_0/\Phi(Y_0)$ with values in $Y_0'/R(Y_0)$ given by commutation is well defined and its values span. In rows 1–8 write this pairing for $N$ as $\beta$, and set $q(dF)=d^2K$ on $E$. Then
$$
R(G_v)/K=\langle\beta(I_v,W),q(I_v)\rangle. \tag{1}
$$

**Proof.** The subgroup for descent is normal in $P$ (characteristic in $N$), and quotienting preserves the required isomorphisms and quotient types, contradicting minimality. For finite 2-groups $\Phi(Y_0)$ is generated by squares, since the corresponding quotient is elementary abelian and the squares belong to every maximal subgroup. Thus $\Phi$ and $R$ are monotone; in particular $R(N)\le R(G_v)$. Modulo $[C_v,N]$, conjugation by $g_v$ changes each element of $N$ by a factor central in $N$ and so fixes $F$. The commutators $c=[n,g_v]$, which generate $C_v$ together with $F$, are inverted by $g_v$, so $[c,g_v]=c^{-2}\in\Phi(C_v)$. This proves the formula for $R(G_v)$.

Modulo $R(Y_0)$ commutators are central elementary, so commutation is biadditive and kills squares in both variables, giving the pairing. In $N/K$, $F/K$ is central elementary, so $q$ is well defined with polar form $\beta|_E$. For (1), $C_v\le D$, and its image $C_v/F=I_v$ consists of the classes represented by the $[n,g_v]$. Modulo $K$, the factors $[F,N]$ and $\Phi(F)$ vanish. Thus the image of $[C_v,N]$ is exactly the span of $\beta(I_v,W)$, while the squares of **all** elements of $C_v$ give exactly the values $q(I_v)$, generating the image of $\Phi(C_v)$. This also proves $K\le R(G_v)\le F$. $\square$

### Lemma 2 (the five-dimensional actions)

In rows 1–6 and 8, $S$ is a pointwise fixed plane and $L$ is fixed pointwise. In rows 1–6, $X=X_0$. In row 8, $|X:X_0|=2$, exactly one $I_v=S$, and the other two $I_v$ meet $S$ in distinct lines. In row 7 there is a basis $(tB,a,b,h,c)$ with $E=\langle a,b,h,c\rangle$ and the only nonzero differences for a basis $x,y$ of $V$ are
$$
\delta_x(tB)=a,\quad \delta_y(tB)=b,\quad \delta_x b=\delta_y a=h.
$$
Here $S=\langle h\rangle$, $L=\langle a,b,h\rangle$ and $I_v=\langle a_v,h\rangle$ for $a_x=a,a_y=b,a_{x+y}=a+b$.

**Proof.** Put $p=\delta_x,r=\delta_y$. These commute and square to zero, and $\delta_{x+y}=p+r+pr$. If $pr\ne0$, choose $w$ with $prw\ne0$. Then $w,pw,rw,prw$ are independent (apply $pr,p,r$ successively). On this four-space the two maps already have rank two, their maximum. If $u$ is outside the four-space, $pu=\alpha pw+\beta prw$ and $ru=\alpha rw+\gamma prw$ with the same $\alpha$ by commutativity. Subtract $\alpha w+\beta rw+\gamma pw$ to get a fixed complement. Here $L=\langle pw,rw,prw\rangle$ and $E$ contains $L$. If $E$ is $L$ plus the fixed complement, then $\dim S=1$ and $pr(tB)\ne0$. Taking $w=tB$ gives row 7.

Otherwise $E$ contains a vector with nonzero $w$-coordinate, so $S=L$, $|J|=2$, $X=X_0$. We recall the exclusion of this case (row 9, `r10_no/review_2.md` II). Each difference on $S$ has the same image line $\langle prw\rangle$. Thus $[H,M]J/J$ is this line and $|K_M|\le4$ since $H/J$ is elementary. Now $\Delta U$ is elementary of order eight (automorphisms of $Y_M$ fix its doubles). Each successive quotient $\Delta^i U/\Delta^{i+1}U$ is an image of $U/\Delta U$ of order at most two. Hence $|\Delta^2U|\ge4$ and $|\Delta^3U|\ge2$. By §1, $|K|=|K_M|=4$ and $K\cap J=1$. Thus $\Phi(F),[F,D]\le K\cap J=1$, so $F,H$ are elementary and $[H,X]=1$.

For $h\in H,d\in D,m\in M$, $[h,d]\in J$ is central and $d^m\in dX$, so $[h^m,d]=[h,d]$. Therefore $D$ centralizes $[H,M]=K_M$. Also $g_v$ inverts and hence fixes each $[h,g_v]$ since $H$ is elementary. Their images fill the common line, so $[H,g_v]J=K_M$ by orders. Since $[H,t]\le J$ is central of exponent two, $t^2$ centralizes $H$. Thus all $m_v$ centralize $K_M$ too. This contradicts transport, as $[K,N]$ projects onto $\Delta^3U\ne0$ modulo $H$.

If $pr=0$, then $L$ is fixed and the three differences are $p,r,p+r$. For rank one, $\dim L=2$, and $p,r$ have independent image lines and a common defining functional (otherwise $p+r$ has rank two). It is nonzero on $E$ by faithfulness, so $S=L$ (row 6). For rank two, $L$ lies in each three-dimensional kernel. If $\dim L=2$, then $S=L$: otherwise $S$ is a line and each map onto $L$ would send $tB$ outside $S$, impossible for the linear map $v\mapsto\delta_v(tB)+S$ to a line. This gives rows 1–5. If $\dim L=3$, each kernel is $L$. On a generator of $E/L$ the restrictions yield three distinct nonzero vectors by linearity and faithfulness, so $S$ is a plane. Now $v\mapsto\delta_v(tB)+S$ into $L/S$ is a nonzero linear functional, giving row 8 and the assertion about its planes. $\square$

## 2. Rows 1–6 and 8: the common plane

In this section $|J|=4$, $[H,P]\le J$ since $S$ is fixed, and $H/J$ is identified with $S$. We have $K_M\le J$, and $C_v\le X_0$ for at least one line, with equality when $\dim I_v=2$ on that line. The map $d\mapsto[d,m_v]J$ is just $\delta_v$ on $E$, and the images for **any two distinct** $v$ span $S$ because the maps add.

### Lemma 3 (two lengths for the cyclic action)

The group $X/H$ is elementary, $F/J$ is a plane, $A\le X_0$ and $T=A\cap F$ satisfies $T/J\simeq 2Y_M$ of order two. We have $\Phi(D)\le T$, $m_v^2\in T$, and either $K\le J$ (short case) or $JK=T$ (long case).

**Proof.** The difference of any automorphism of $C_4\times C_2^4$ takes values in the elements killed by two and kills the doubles. The rank of $\Delta$ on $U$ modulo $2Y_M$ is $\dim S-1=1$, whereas $|\Delta U|=4$. Thus $\Delta U$ contains $2Y_M$ and its own image under $\Delta$ is contained there by rank-one nilpotence on the image of $U$ in $Y_M/2Y_M$. This gives the assertions about $A,T,K$. Squares in $D$ lie in $A\cap F$. Squaring $m_v=g_vt^{-2\epsilon_v}$ modulo $F$ gives zero in $Y$: $tF$ has order four and the differences of $tF$ belong to the elementary $D/F$. $\square$

### Lemma 4 (centralizing the long case)

If $JK=T$, then $T$ is central elementary in $P$.

**Proof.** Put $C=J\cap K$, so $|C|=|K|/2$.

First suppose $|K|=2$. Then $[F,D]=[J,N]=\Phi(F)=1$: each lies in $K\cap J$, using that $F/J$ is elementary. Thus $H$ too is elementary. The action of $N$ on $F$ has order two: it is generated by $t$, changes $F$ by a central line and is nontrivial since $K\ne1$. Thus the action of $M$ on $H$ also has order two. If $[J,M]\ne1$, this order-two action restricts faithfully to $J$, so $D$ centralizes $H$ since it centralizes $J$. Choose the two independent directions $v_i$ on which the action on $H$ is nontrivial, using specifically the shifted lifts $m_i=g_{v_i}t^{-2\epsilon_{v_i}}$ of §1. By Lemma 3 each $m_i^2\in T=JK$. It is fixed by $m_i$, hence by all of $M$ since the actions on $J$ of the two lifts coincide and $K$ is central. For any $u\in M$, the square identity gives $[[m_i,u],m_i]=1$ since $H$ is elementary. Thus $[m_i,u]$ is fixed by all of $M$. Also $D'\le J$ is fixed by $M$ since $[D,M]\le H$ centralizes $D$. These commutators generate $H$ (take their normal closure), a contradiction. Therefore $J$ is central and $T=JK$ is central elementary.

Now suppose $|K|=4$. Then $K_M=J$ and $T/C$ is central elementary modulo $C$, being the product of two normal lines. For a line with $C_v\le X_0$ we have $R(G_v)\le T$ since $[F,P]\le JK$, $[H,P]\le J$ and $X_0/J$ is elementary. Hence both $\Phi(R(G_v))$ and $[R(G_v),G_v]$ lie in $C$. The same containment holds for the two kernels, since $K,J\le T$. Each rule is monotone; if nontrivial on $N$ it must give $C$ on $N$, on $M$ by equal order and containment, and on all $G_v$ by inclusion and equal orders. This contradicts Lemma 1. Thus $J,K$ are elementary and central in $M,N$, respectively. In particular $H$ is abelian: for fixed $h\in H$, $[h,M]\le J$ is central in $M$, so this commutation kills $M'$. Hence $F$ is abelian too.

Suppose $[J,t]\ne1$. Then its fixed line on $J$ is $C$, so $\Phi(H)\le C$ by normality and order at most two. Also $\Phi(F)\le C$. If nontrivial these are both $C$; then $\Phi(X_0)=C$ since $[F,D]\le C$. By monotonicity $\Phi(C_v)$ contains $C$ on every line and equals it on one, hence on all. Descent excludes this, so $H,F$ are elementary.

Modulo $C$, consider $b_d(hJ)=[h,d]C$ for $d\in D$, valued in $J/C$. This is linear in $dX_0$ since $[H,F]\le C$, and linear in $hJ$ since $J$ centralizes $M$. The identity
$$
[d^2,m_v]=[d,m_v]^2[[d,m_v],d]
$$
gives $b_d(\delta_v d)=0$ because $d^2\in T$ and $[T,P]\le C$. Hence $b=0$. Indeed on the plane $D/X_0$ the bilinear form $(d,e)\mapsto b_d(\delta_v e)$ is alternating for each $v$. If the map $d\mapsto b_d$ has rank one, every such form is zero, contradicting the span of the $\delta_v$; if it has rank two, each nonzero $\delta_v$ would give the unique nonzero alternating form, impossible since the restrictions are faithful and add.

Thus $[H,D]\le C$, implying $[H,F]=1$ by conjugating $[h,d]$ by $t$: $h$ changes by $J$ central in $M$, and $d$ changes by $[d,t]$, which together with $D'$ generates $F$. For a direction $v_0$ with $[t,m_{v_0}]\in X_0$, the same argument gives $[[H,m_{v_0}],t]=1$ since $H$ centralizes $X_0$. Therefore $[H,m_{v_0}]\le C$. The maps $hJ\mapsto[h,m_v]C$ add in $v$ because $[H,D]\le C$. Each kills $\delta_v E$: modulo $C$, the element $[d,g_v]$ differs from $[d,m_v]$ by an element of the central elementary $T/C$ (use $[d,t^2]\in K$); it is inverted by $g_v$, and $t^2$ acts trivially on $H$ there. The two remaining maps coincide and their kernels together span $S$, so both vanish. This contradicts $K_M=J$. Hence $J$ is central in $P$.

It remains to centralize $K$. It suffices to show $[F,X]=1$: then $M$ changes $F$ by central involutions in $J$ and $N$ by elements centralizing $F$, hence fixes $[F,N]$ and $\Phi(F)$. We have $[H,X]=1$ since $[H,P]\le J$ is central, hence $[F,X_0]=1$. Only row 8 needs more. Choose $e\in X\setminus X_0$. If $[e,t]\in T$, adjust $e$ by $F$ to get $[e,t]\in J$, using $\Delta(FH/H)=TH/H$. Since $[e,D]\le J$, commutation with $e$ then kills $N'=F$. Otherwise the condition $[e,t]\notin T$ is unchanged by multiplying by $X_0$, since $[X_0,t]\le T$. We may therefore choose $e$ in a $C_v\not\le X_0$. Then $R(G_v)$ contains $[e,t]$ generating $F/T$. If $[F,e]\ne1$, we have $[[e,t],e]\ne1$ in $C$ because $T$ centralizes $N$, and $[[e,t],t]\notin J$ by $\Delta(FH/H)=TH/H$ and $\Delta(TH/H)=0$. Thus $[R(G_v),G_v]$ has order at least four, impossible by the earlier bound on the line with $C_v=X_0$. This proves centrality of $K$. $\square$

### Lemma 5 (long case impossible)

**Proof.** By Lemma 4, $\Omega_1(Z(N)\cap F)$ contains $T$, of order eight. Transport gives a subgroup of order at least eight in $H$ central elementary in $M$, containing $J$ if one takes the entire $\Omega_1(Z(M)\cap H)$. It is proper since $K_M\ne1$. Thus for some nonzero linear functional $l$ on $S=H/J$ we have, in additive notation in $J$,
$$
h^2=l(hJ)s,\qquad [h,u]=l(hJ)b(u)\quad (h\in H,\ u\in M).
$$
Here $b$ is additive since $[H,M]\le J$ is central. For $d\in D$, $d^2\in T$ is central, so the square identity gives $b(d)=s$ whenever $l(\delta_v d)=1$. Likewise $b(m_v)=s$ then: $[d,g_v]$ equals $[d,m_v]$ times a central element of $T$ because $[D,t^2]\le K$, and is inverted by $g_v$; $t^2$ centralizes $H$. For some fixed $v$ the indicated $d$ form a nonempty coset of an index-two subgroup, hence generate $D$. For some fixed $d$ the indicated $v$ are two independent directions. So $K_M\le\langle s\rangle$. This is impossible if $|K|=4$, and if $|K|=2$ we already saw that $H$ is elementary. $\square$

### Lemma 6 (the intrinsic even subgroup)

In rows 1–8, write $E_0(Y_0)=\{u\in Y_0:u^2\in Y_0'\}$. This is a characteristic subgroup, and
$$
E_0(N)=D\langle t^2\rangle,\qquad L_v^*=E_0(G_v)=\langle D,t^2,g_v\rangle.
$$
In particular the $L_v^*$ are isomorphic.

**Proof.** This is the inverse image of the elements killed by two in the abelianization. $G_v'/F\le D/F$ while $N/D=C_4$, so an element of $N$ has square in $G_v'$ exactly when its $t$-coordinate is even. Now use $g_v^2=1$. $\square$

### Lemma 7 (the short case has a central plane)

If $K\le J$ then $|K|=2$, $J$ is central elementary in $P$, and $X_0$ is abelian.

**Proof.** Here $[H,P],[F,P],\Phi(X_0)\le J$. For at least one line $R(G_v)\le J$. If $K=J$ then $K_M=J$ too and all $R(G_v)=J$ by inclusion and order, giving descent. Thus $K,K_M$ are normal lines. If distinct they generate $J$ and centralize $P$.

Record two facts for **all** short cases, including distinct $K,K_M$. We have $\Delta^2U=0$ by §1, so $\ker(\Delta|_U)=\Delta U$ since both have order four. On every line $w_v=[t^2,g_v]\in F$, as its class in $Y$ is $2(\sigma_v-1)(tF)=0$ by the exponent of $D/F$. For $e_v=[t,g_v]$ we have $e_v^2\in J$ since $X/H$ and $D/F$ are elementary. Therefore
$$
w_v=e_v^t e_v,\qquad w_v H=\Delta(e_v H).
$$
In particular $w_vJ$ depends only on $e_vX_0$.

Suppose $K=K_M$. Then $\Phi(H)=\Phi(F)=1$: otherwise both equal $K$, and $[H,F]\le K$ gives $\Phi(X_0)=K$. Each $\Phi(C_v)$ contains $K$ and one is contained in $K$, giving descent. On every line with $C_v\le X_0$, $R(G_v)=J$, since equality with $K$ on one line would give equality everywhere and descent. For rows 1–6 this applies to all lines, so $[J,G_v]\le K$ (use $J\le F,H$ and $P=MN$); equality on one line gives descent on all by $[R(G_v),G_v]$. Hence $J$ is central.

In row 8 let $v_0$ be the line with $C_{v_0}=X_0$. For $v\ne0,v_0$ we have $e_v\in X\setminus X_0$ by Lemma 2, so $w_v\in F\setminus J$ by the preceding kernel computation. Also $w_v=e_v^t e_v\in R(G_v)$ since $e_v\in C_v$, and $R(G_v)=K\langle w_v\rangle$ by order. It is inverted by $g_v$ and belongs to the elementary $F$, so $[R(G_v),G_v]\le K$ on both such lines. On $v_0$ this containment holds because $R(G_{v_0})=J$. If any of the three were nontrivial all would equal $K$, giving descent with $R$ on the kernels. Thus $[J,G_{v_0}]=1$, in particular $[J,N]=1$.

For every $v$ the generators $D,t^2,g_v$ of $L_v^*$ have pairwise commutators in $H$ or equal to $w_v$ or its inverse. Indeed $[D,t^2]\le K$ and $[D,g_v]\le H$ since $K\le H$. Here $[H,t^2]=1$ since $[H,t]\le J$ centralizes $N$ and $J$ is elementary. Also $[H,M]\le K$ and $[w_v,N]\le K$, $[w_v,g_v]=1$. Therefore $\gamma_3(L_v^*)\le K$ (compute modulo $K$); by Lemma 6 and descent these triple groups are trivial. Thus $[D,m_v]$ centralizes $D$ since it differs from $[D,g_v]$ elementwise by central factors of $K$. The images span $H/J$ and $J$ centralizes $D$, so $[H,D]=1$. By Lemma 1 on $v_0$, $J=K[H,t]$ since $C_{v_0}=X_0$ and $\Phi(X_0)\le K$. But $M$ fixes $[H,t]$ pointwise: it moves $H$ by central factors in $K$ and $t$ by factors in $D$, centralizing $H$ and $[H,t]$. Hence $J$ is central in this case too.

Finally $J$ is elementary (two distinct normal lines or a subgroup of elementary $F$). Since $[X_0,P]\le J$ is central, commutation with $X_0$ kills $P'$, proving the last assertion. $\square$

### Lemma 8 (the derived action seen intrinsically)

In the short case put $Z_N=\Omega_1(Z(N)\cap F)$, $Z_M=\Omega_1(Z(M)\cap H)$ and $r=\dim H/Z_M=\dim F/Z_N$. Then $J\le Z_N,Z_M$, $r=1$ or $2$. Let $\lambda$ denote the nonzero functional on $M/A$ defined by squaring into $2Y_M$, with restriction $p$ to $D$. For any nonzero functional $l$ on $H/J$ killing $Z_M/J$, the matrix
$$
(dX_0,v)\longmapsto l([d,m_v]J)=l(\delta_v d)
$$
has rank one. If $p\ne0$, it has the form $p(d)\rho(v)$ for some nonzero $\rho$. If $p=0$, it has the form $\rho'(d)\lambda(m_v)$. In the former case **all** the maps $\delta_v$ kill $\ker p$ on $D$ if $r=2$.

**Proof.** The first assertions follow from Lemma 7, $K_M\ne1$ and the orders. Both $K\le J\le Z_N$ and $K_M\le J\le Z_M$, so the pairings modulo $Z_N,Z_M$ are projections of those in Lemma 1. Also $p$ kills $X_0$, since $X_0/H=\Delta U$ is elementary. The commutator pairing into $F/Z_N$ vanishes on $E_0(N)\times E_0(N)$ by $D'\le J$, $[D,t^2]\le K\le J$. Thus the transported pairing into $H/Z_M$ vanishes on $\ker\lambda\times\ker\lambda$. Composing with $l$ gives a form $\lambda\wedge \mu$ (pair with a single vector off the hyperplane to obtain $\mu$). It kills $D\times D$ as well, so if $p\ne0$ subtract a multiple of $\lambda$ from $\mu$ to make $\mu|_D=0$. If $p=0$, $\lambda$ factors through $V$. These give the stated formulas, nonzero because the mixed values span $S$. When $r=2$ the functionals separate all of $S$. $\square$

### Lemma 9 (short case, non-elementary derived kernels)

The short case with $\Phi(H)\ne1$ is impossible.

**Proof.** $H,F$ are abelian by Lemma 7 and have distinct square lines $K_M,K$ (Lemma 7's common-line exclusion). Squaring on $H/J$ defines a nonzero $l$ as in Lemma 8. For $w_v=[t^2,g_v]\in F$, the squares in $(L_v^*)'$ generate exactly
$$
\Phi((L_v^*)')=\langle [d,m_v]^2\ (d\in D),\,w_v^2\rangle .
$$
Indeed $D'\le J$, $[D,t^2]\le K$, and $[D,g_v]$ differs from $[D,m_v]$ by central involutions. All commutators lie in the abelian $X_0$ and conjugating them changes them by central involutions in $J$. The $H$ contribution is $K_M$ on exactly two lines by Lemma 8. The $F$ contribution is trivial in rows 1–6, and in row 8 is either always trivial or $K$ on exactly the two lines other than $v_0$: modulo $J$, $w_v$ is determined by $[t,g_v]$ modulo $X_0$, as $X/H$ is elementary and $\Delta$ kills $X_0/H$. The latter coordinate is linear in $v$ by the module description. Thus the logarithms of the three orders sum to two or four, not divisible by three, contradicting Lemma 6. $\square$

### Lemma 10 (short case, elementary derived kernels)

The remaining short case is impossible.

**Proof.** $X_0$ is now elementary. Write $a$ for an element of $T$ generating $T/J$. For any $d\in D$ put $f_d=[d,t]$. The map $dX_0\mapsto f_dJ$ is an isomorphism $D/X_0\to F/J$ by the kernel computation for $\Delta$ in Lemma 7. We will repeatedly use
$$
[f_d,d]=[d^2,t]=[a,t]^{p(d)}. \tag{2}
$$
In particular $[f_d,e]$ is bilinear in $dX_0,eX_0$, with values in $K$; if its diagonal is zero it is alternating.

If $p=0$, $\lambda$ factors through $V$, and Lemma 8 forces $r=1$: if $r=2$ all $\delta_v$ on $D$ would vanish for a nonzero $v\in\ker\lambda$, contrary to faithfulness. For $r=1$ the alternating map $(d,e)\mapsto[f_d,e]$ in (2) has rank at most one since it factors in its first argument through $F/Z_N$; hence it is zero. Thus $D$ centralizes $F$ and $C_N(F)=E_0(N)$ as the action is nontrivial and $[F,t^2]=1$. Transport gives $C_M(H)=E_0(M)$. For a direction with $\lambda(m_v)=1$, choose $d$ with $l(\delta_v d)\ne0$ by Lemma 8. Then $[d,m_v]\notin Z_M$ but $m_v$ centralizes it: $[d,g_v]$ is inverted and elementary and differs from $[d,m_v]$ by a central element of $K$, and $t^2$ centralizes $H$. Since $m_v$ generates $M$ modulo $C_M(H)$, this would put $[d,m_v]$ in $Z_M$, a contradiction.

Suppose $p\ne0$. Then $[a,D]=1$: choose $d$ with $p(d)=1$ and use $d^2\in aJ$ and $[d,D]\le J$ central elementary. Also $t^4=1$, since $\Phi(M)\le X_0$ and $M\simeq N$. We claim
$$
[w_v,D]=1\qquad(w_v=[t^2,g_v]).
$$
If some $\lambda(m_v)=1$, then necessarily $\epsilon_v=1$. Since $t^4=1$ and $g_v^2=1$,
$$
m_v^2=g_vt^{-2}g_vt^{-2}=[t^2,g_v]^{-1}=w_v^{-1}=w_v,
$$
where the last equality uses that $w_v\in F$ and $F$ is elementary. Hence that $w_v$ lies in $aJ$. As in Lemma 9 the three $w_v$ modulo $J$ lie in a common line or are all zero, proving the claim. Otherwise $E_0(M)$ is generated by the $m_v$ and $\ker p$ in $D$. Their squares lie in $J$, and their pairwise commutators in $Z_M$ by Lemma 8's proof. Hence $E_0(M)^2\le Z_M$, and $E_0(N)^2\le Z_N$ by transport. In particular $a\in Z_N$ since $p\ne0$. Now the bilinear map in (2) is alternating and has a nonzero radical vector in the first argument corresponding to $aJ$, so is zero. This proves the claim also in this case.

For $h\in H$, write $b_d(hJ)=[h,d]$ in the line $K_M$. This is linear in both arguments and kills $X_0$ in the $d$ slot. We have
$$
\gamma_3(L_v^*)=\langle b_d(\delta_v e): d,e\in D\rangle. \tag{3}
$$
Indeed $D'$ and $[D,t^2]$ are central, $w_v$ commutes with $D,t^2,g_v$ by the claim and inversion, and $[e,g_v]$ differs from $[e,m_v]$ by central involutions. It commutes with $g_v$ by inversion and with $t^2$; the remaining commutators are central. This proves (3).

If $r=1$, $b_d$ is a multiple of the single $l$ in Lemma 8, so the right side of (3) is trivial on one line. If $r=2$, $\delta_v e=p(e)h_v$ where $h_v$ runs over the three nonzero elements of $S$ by Lemma 8 and faithfulness. For $e$ with $p(e)=1$ the identity
$$
b_e(h_v)=[e^2,m_v]=[a,m_v]
$$
is independent of the choice of $e$, so $b_d=0$ for $p(d)=0$. Thus again (3) is trivial on at least one line, by the kernel of the one remaining linear functional on $S$. Equality of the three orders now gives $[H,D]=1$ in both cases, by spanning.

If $r=1$, for each of two independent directions $v$ some $[d,m_v]$ is outside $Z_M$, yet centralized by $m_v$ by inversion as above. Together with $[H,D]=1$ this contradicts $K_M\ne1$. For $r=2$ we use the diagonal triple identity on $M$. For $u\in E_0(M)$,
$$
[[y,u],u]=1\qquad(y\in M). \tag{4}
$$
To see this, take $d$ with $p(d)=1$. For $u\in D$ the assertion is clear. Otherwise $u$ lies over $v$, and $[d,u]J=h_v$ is killed by commutation with $u$ since $[d,m_v]$ is centralized by $m_v$ and $[H,D]=1$. Every $[y,u]J$ is a multiple of $h_v$, since $E_0(M)$ is isotropic modulo $Z_M=J$ and $d$ complements it. This proves (4). Transport to $N$ and apply (2): $[a,t]=1$. Since already $[a,D]=1$, this puts $a$ in $Z_N$, contradicting $r=2$. $\square$

## 3. Row 7: regular plus one trivial direction

Use the basis of Lemma 2, writing $t$ also for $tB$ and using the same letters for lifts of the other vectors in $D$, with $h$ lifted in $H$. Here $|J|=8$, $A=X_0$ since $A\le X_0$ by round 9 NO Lemma 3 and $[A:H]=[X_0:H]=2$. Moreover $K_M,K\le J$: $H/J$ is a normal line, and $\Delta U=F H/H=2Y_M$ is killed by $\Delta$. The space $U_1=F/K$ has dimension $m\le3$ and $Z=J/K$ has dimension at most two. Projection to $F/J$ gives a nonzero form
$$
\beta_0=t^*\wedge\lambda,\qquad \lambda(d)= [d,t]J\quad(d\in E)
$$
where we identify $F/J$ with the binary field. Indeed $D'\le J$, $[H,N]\le J$ and $\lambda$ is nonzero on $\langle a,b,c\rangle$ because commutators generate $F$. On $M/A$ commutation into $H/J$ has rank four: $D/A$ has basis $a,b,c$, is isotropic, and its cross-pairing with $x,y$ has rank two by Lemma 2. Hence the scalar forms on $N$ (all compositions of $\beta$ with functionals) must include a form of rank four, and $m\ge2$.

### Lemma 11 (commutator table)

Put $a_1=a,a_2=b$ and in $U_1$ write
$$
f_i=\beta(a_i,t),\quad z=\beta(c,t),\quad w=\beta(a,b),\quad k=\beta(h,t),\quad
r_i=\beta(a_i,c),\quad u_i=\beta(a_i,h),\quad u=\beta(h,c).
$$
Then $u=u_1=u_2=q(h)=0$, and $V$ fixes $Z$ pointwise.

**Proof.** Write $D_i$ for the difference on $U_1$ under $x,y$ respectively, not the differences on $W$. Equivariance gives, for $i\ne j$,
$$
\begin{array}{c|cccccccc}
 & w & k & r_i & r_j & u,u_1,u_2 & f_i & f_j & z\\ \hline
D_i & u_i & u_i & 0 & u & 0 & 0 & w+k+u_i & r_i
\end{array}
$$
and $D_i q(a_i)=0$, $D_i q(a_j)=q(h)+u_j$. For example $x$ sends $(t,b)$ to $(t+a,b+h)$, proving its entry on $f_2$. Also $q(a_i)\in Z$: $a_i$ lifts into $X$ and $X/H$ is elementary, while $D/F$ is elementary. The same holds for $q(h)$. On $Z$ the two differences are zero or copies of the same rank-one square-zero map, since a 2-subgroup of $\mathrm{GL}(2,2)$ has order at most two. Thus $u=0$ from the entries on $r_i,r_j$.

If $V$ fixes $Z$ then the table and the square identities immediately give $u_i=q(h)=0$. Otherwise $m=3$ and $K,K_M$ are distinct normal lines since $[J,M]\not\le K$. Then $H$ is abelian because $[H,M]\le K_M$ is central, $F$ is abelian by transport, and $\Phi(J)\le K\cap K_M=1$. If $F,H$ are not elementary, squaring on each is a homomorphism with kernel exactly $J$ (index two). So **squaring commutators** yields intrinsic scalar forms on the two kernels of ranks two and four respectively by the paragraph before the lemma. This is impossible. Thus $F,H$ are elementary, and in particular $q(h)=0$.

Choose a basis $x,y$ so that $D_1|_Z=0$ and $D_2|_Z\ne0$. The regular basis adapts by taking $a=\delta_x t,b=\delta_y t,h=\delta_x\delta_y t$ and $c$ unchanged. Then $u_1=D_1w=0$ and $u_2=D_1 q(b)=0$. Now $D_j f_i=w+k$ for $i\ne j$.

By (1), $R(G_v)/K$ is spanned by $f_v=\beta(a_v,t)$, $w,k$, $r_v=\beta(a_v,c)$ and $q(a_v)$, all except $f_v$ in $Z$. If both $f_i\in Z$ then $D_1 f_2=0$ and $w=k$, so the $f_i$ are fixed. The other generators of $Z$ are $w,k,r_1,r_2$ (the sole generator outside $Z$ is then $z$); they are fixed too, impossible.

Otherwise the linear map $v\mapsto f_v+Z$ has rank one, so there is a unique nonzero $v_0$ with $f_{v_0}\in Z$. Set $P_v=R(G_v)/K$. All have equal dimension by isomorphism. Since $P_{v_0}\le Z$ while the other two contain a vector outside $Z$, this dimension is one or two. If it is one, each outside line intersects $Z$ trivially, so $w=k=0$ and $r_v=0$ on both outside lines. Those two directions are independent, giving $r_1=r_2=0$. Then the table fixes all commutator values, impossible. Hence $P_{v_0}=Z$.

Each $P_v$ is $V$-stable: $G_v$ is normal in $P$, its $R$ is characteristic, and $N$ acts trivially on $F/K$. For $v\ne0,v_0$, $P_v\cap Z$ is a line by dimension. It must be fixed pointwise, and $Z^V$ is just one line since $D_2|_Z$ has rank one. Hence $w,k,r_v,q(a_v)$ on **each** outside direction belong to $Z^V$. The remaining $r_{v_0}$ is the sum of the two others; the remaining square is the sum of the two others and $w$ by polarization. Thus every listed generator of $P_{v_0}=Z$ except possibly $f_{v_0}$ belongs to $Z^V$. This forces $f_{v_0}\notin Z^V$.

Consequently $w+k\ne0$ by the table. Since $D_1 f_2=w+k$ and $D_1|_Z=0$, we have $f_2\notin Z$; $f_1\in Z$ since otherwise $D_1$ kills both $Z$ and a vector outside it. In particular $D_1$ maps $U_1$ onto the fixed line generated by $w+k$, and $D_2$ has the same image (it kills $f_2$).

To finish this configuration, use that $[J,M]=K_M$ and the images $D_i U_1$ are in the line $K_M K/K$ by the preceding description. Thus $[F,P]\le K K_M$ is central, giving $[F,X]=1$. Moreover $[J,D]\le K\cap K_M=1$, and $[H,D]\le K\cap K_M=1$ because $u_i=u=0$. For $i=1,2$ and $j\ne i$, $[a_j,m_i]$ represents $h$ modulo $J$. Since $[a_j,t^2]\in K$ (the derived subgroup of $N/K$ is central elementary), inversion of $[a_j,g_i]$ implies $[a_j,m_i]$ is fixed by $m_i$ modulo $K$, using $[H,t^2]\le K$. Thus $[a_j,m_i]$ is fixed by $m_i$ in $H$, as $K\cap K_M=1$. For $i=1$, $m_1$ centralizes $J$ by $D_1|_Z=0$. Therefore $m_1$ centralizes all of $H$. In $M$ the kernel of the action on $H$ has index two, since $D$ and $m_1$ centralize it and $[J,m_2]\ne1$. Transport gives $[N:C_N(F)]=2$.

The planes $P_v$ are distinct: modulo $Z^V$ the two outside generators have sum $f_{v_0}+Z^V\ne0$. They all contain $K_M K/K=Z^V$. For actual elements $a'_v=[t,g_v]$, $f'_v=[a'_v,t]$, we have $R(G_v)=KK_M\langle f'_v\rangle$: modulo $K$, $f'_v$ is $f_v$ or $f_v+k$ since $\delta_{x+y}t=a+b+h$, and $k\in Z^V$. Also
$$
(f'_v)^{g_v}=[(a'_v)^{-1},t a'_v]=[a'_v,t]^{-1}=f'_v
$$
by the commutator identity and the exponent of $F$. Both $K$ and $K_M$ are normal lines in $P$ (characteristic in the normal kernels), hence central; in particular $[K_M,N]=[K,M]=1$. Therefore $[R(G_v),G_v]=[f'_v,N]$.

Fix $n_0$ generating $N$ modulo $C_N(F)$. There is a well-defined linear map
$$
F/(KK_M)\longrightarrow K,\qquad zKK_M\longmapsto[z,n_0].
$$
Indeed $KK_M$ centralizes $N$, and $[F,N]\le K$ is central. The map is nonzero by the choice of $n_0$; its kernel is the line of classes whose lifts centralize $N$. The three $f'_v$ represent exactly the three nonzero vectors of the domain by distinctness of the planes. Thus precisely one of the three $[R(G_v),G_v]$ is trivial, contradicting isomorphism. This finishes the proof. $\square$

### Lemma 12 (row 7 impossible)

**Proof.** By Lemma 11, $h$ is radical on $E$, and $q(h)=0$. We first show $K_M=K$. Work modulo $K$. The image of $J$ is fixed by $P$, $h$ commutes with $D$ and $h^2=1$ there. For $i\ne j$, $[a_j,g_i]$ represents $h$ modulo $J$ in the following sense: $[a_j,m_i]\in H$ represents $hJ$, and $[a_j,t^2]\in K$. This commutator has order at most two in the calculation quotient, hence is fixed by $g_i$. Therefore $h$ commutes with $g_i$, and with $m_i$ since $[h,t^2]\in K$. Thus $H$ is central elementary in $M$ modulo $K$, giving $K_M\le K$ and equality by orders.

In particular $\Phi(A)=\Phi(HF)\le K$, since $[H,F]\le K_M$. Thus $M^4\le K_M$ and transport gives $N^4\le K$, in particular $t^4\in J$.

Suppose $\lambda(a)=\lambda(b)=0$. Then $\Delta(X/H)=0$: $X$ is generated by $F,H$ and lifts of $a,b$, and $\Delta$ kills $FH/H=2Y_M$. Consequently $\tau^2=1$ on $Y_M$ since $\Delta^2=0$ and $2\Delta=0$. Squaring $g_v=m_vt^{2\epsilon_v}$ modulo $H$ now gives $m_v^2\in H$. The lifts of $a,b$ also square into $H$. Thus the characteristic hyperplane $E_0(M)/A$ contains these lifts and those of $x,y$. Commutation into $H/J$ has rank four on this hyperplane by the same cross-pairing as before Lemma 11. But $E_0(N)/B=E$ and every scalar form has $h$ in its radical there, so has rank at most two on this four-space. This contradicts transport.

Otherwise some $f_i$ is outside $Z$. Since $D_i f_i=0$ and $D_i Z=0$, we have $D_i=0$ on $U_1$. Thus $w=k$ and both differences kill the two $f_i$, hence vanish on $U_1$. In particular $r_1=r_2=0$. We must have $w\ne0$: otherwise $E$ is totally isotropic for all the scalar forms, incompatible with rank four on $W$. By (1)
$$
R(G_v)/K=\langle f_v,w,q(a_v)\rangle.
$$
One $f_{v_0}$ belongs to $Z$ and the other two do not, so common dimension must be two and $\dim Z=2$. Hence $m=3$, $|K|=2$. For the two outside lines $q(a_v)\in\langle w\rangle$, so the square identity gives the same on the third. Thus $f_{v_0}\notin\langle w\rangle$. The three planes are distinct, contain $\langle w\rangle$, and cover $U_1$. Now $[F,P]\le K$ and $\Phi(F)\le K$, so the three $R(G_v)$ have their squares and commutators with $G_v$ in $K$. If all $[R(G_v),G_v]\Phi(R(G_v))$ were trivial, their covering would make $F$ central elementary in $N$, impossible. Therefore all three groups from this rule equal $K$, giving descent with $K=K_M$. $\square$

## 4. Rank-five conclusion

### Proposition 13

At order 4096, $N/F$ cannot have type $C_4\times C_2^4$.

**Proof.** Lemmas 5, 9 and 10 exclude rows 1–6 and 8. Lemma 12 excludes row 7. Row 9 was excluded in round 10 NO review II. $\square$

## 5. The four-dimensional case (rows 10–13)

Here $Y$ and $Y_M$ have type $C_4^2\times C_2^2$. Write $Y[2]=\ker(2:Y\to Y)$, and similarly for subgroups. By the direct sum in §1,
$$
Z_0\simeq C_4\times C_2^2,\quad Z_0\cap2Y=2Z_0,\quad
O:=\pi(Y[2])=\pi(Z_0[2])\le E,\quad \dim O=2 .
$$
The plane $O$ is invariant. Put $\eta_v=\sigma_v-1$ on $Y$. Its image is contained in $Z_0$, and $\eta_v^2=-2\eta_v$.

**The action is a plane.** By `r9_no/draft_2.md`, Lemma 4, it is a plane or regular. In the regular case $E$ has basis $a,b,h$ as in Lemma 2 without $c$. Every invariant plane in $E$ contains $h$, since a vector outside $\langle h\rangle$ produces $h$ under one of the differences. Modulo $\langle h\rangle$, the three $\delta_v(tB)$ represent the three nonzero vectors of $E/\langle h\rangle$. Choose directions $x,y$ with $\delta_x(tB)\notin O$ and $\delta_y(tB)\in O$. In $Y$ write
$$
a_0=\eta_x(tF),\qquad b_0=\eta_y(tF),\qquad h_0=\eta_x b_0=\eta_y a_0.
$$
Here $b_0$ is killed by two because $\pi^{-1}O=Y[2]$, whereas $a_0$ has order four. The four elements $tF,a_0,b_0,h_0$ generate $Y$ since they project to a basis. Now $\eta_y$ kills $b_0$ and $h_0$ by $\eta_y^2(tF)=-2b_0=0$ and commutation. Thus $|\eta_yY|=4$. But $\eta_xY$ contains $\langle a_0,h_0\rangle$ of order eight, impossible by §1.

In the plane case $L=S$ is fixed pointwise. In fact $S=O$: otherwise $E=S+O$, so $\sum_v\delta_vE\le O$, a contradiction. Thus
$$
Q\le X/F\le Z_0[2],\qquad |Q|=4\ \text{or}\ 8.
$$
For rank two every $\eta_v Y$ has order four. Indeed it projects onto $S$, and if it had order eight it would equal $Z_0[2]$; then $\eta_v^2=0$ implies that $\eta_v$ factors through $Y/Z_0[2]\simeq C_4\times C_2$, which has no elementary quotient of order eight. For rank one the common image order is two or four since the kernel of $\pi$ on $Z_0$ has order two.

**Why $|Q|=8$ is impossible.** In this case $X=X_0$, $|J|=2$. Both ranks for $\Delta$ in §1 are one, so $\Delta U$ of order eight contains $2Y_M$ and $\Delta Y_M=\Delta U$. If $|2U|\le2$, then $\tau$ fixes $2U$ pointwise, so $2\Delta U=0$. Consequently $\Delta$ kills $2Y_M\le U$, contradicting $|\ker(\Delta|_U)|=2$. Hence $2U=2Y_M$, $U\simeq C_4^2$ and $\Delta U$ is of type $C_4\times C_2$. Since the induced difference modulo doubles has rank one and is nilpotent, $\Delta^2U\le 2U$; equality holds since $U/\Delta U$ surjects onto $\Delta U/\Delta^2U$. Thus $|K|\ge4$ by §1.

Here is the rest of `r10_no/review_2.md` I in these terms. The fixed plane gives $K_M\le H\cap B$ since $[H,M]\le B$ and $\Phi(H)\le J$. This intersection has order four, so $K_M=H\cap B$ and $K$ maps isomorphically to $2U$ modulo $H$; $K_M$ too is elementary. If the images $\eta_vY$ project injectively (rank two, or rank one and order two), they kill the possibility of nontrivial action on $Q$: $\eta_v Q\le\eta_vY\cap2Y=0$ since $\pi Q=S$ is fixed. This gives $K_M\le J$, impossible.

Otherwise each $\eta_vY$ is the entire inverse image in $Z_0[2]$ of the line $I_v$. These are three distinct lines by round 9 Lemma 4. Since $F/J\simeq\Delta U$ is not elementary, $\Phi(F)$ is a line disjoint from $J$. Thus $F'\le\Phi(F)\cap J=1$; $F,H$ are abelian of type $C_4\times C_2^2$, with $\Phi(H)=J$ since $Q$ is elementary. Also $[H,N]\le J$ central implies $[H,F]=1$, so $X_0$ is abelian. Now $C_v=FH_v$ where the $H_v$ are the three maximal subgroups of $H$ containing $H\cap B=K_M$ (preimages of $I_v$). Exactly one is $H[2]$, since $K_M$ is elementary. Thus the square subgroups of the $C_v$ have orders $2,4,4$, using $F^2\cap H^2=1$, a contradiction.

**The common order-four data.** We have $|Q|=4$ and $\pi$ identifies $Q$ with $S$, so $|J|=4$, $[H,P]\le J$ and $K_M\le J$. As $Q$ misses $2Z_0$,
$$
D/X_0\simeq Z_0/Q\simeq U/\Delta U\simeq C_4.
$$
Indeed a generator of order four in $Z_0$ still has order four modulo $Q$. Choose $dX_0$ generating $D/X_0$; then $D=\langle d,H,F\rangle$, $d^4\in J$ by the exponents of both abelianizations, and
$$
U=\langle dH\rangle\oplus\Delta U,\qquad
X\le X_*:=X_0\langle d^2\rangle
$$
since $\exp U=4$ and $Z_0[2]=Q+2Z_0$ with $2Z_0=\langle d^2F\rangle$. In particular $dB,tB$ give a basis modulo $S$.

**Rank one (row 10).** The differences on $W$ have a common kernel hyperplane not containing $dB$ (round 9 Lemma 4). Choose $t_0=t$ or $td$ to put $t_0B$ in this hyperplane. Then $\eta_v(t_0F)\in2Z_0$ depends linearly on $v$ since $\sigma_v$ fixes $2Z_0$ pointwise. On a nonzero direction it vanishes, and $\eta_vZ_0\le Q$ projects injectively to a line. Therefore $|\eta_vY|=2$ there, hence everywhere, and $\eta_vY=\eta_v Z_0$ for every direction. This gives $Q=\sum_v\eta_vZ_0=\sum_v\eta_vY$, $X=X_0$. The three values $\delta_v(dB)$ are the three nonzero vectors in $S$.

**Rank two (rows 12 and 13).** Each $\delta_v$ induces an isomorphism $W/S\to S$, and the differences add because they kill $S=L$. Again $\delta_v(dB)$ runs through the three nonzero vectors of $S$. At least one $C_v=X_0$: if $X=X_0$ this follows by orders; otherwise $X/X_0$ is a normal line in $P/X_0$. The map $v\mapsto[t,m_v]X_0$ is then linear, well defined since $[t,D]\le F$. On a nonzero direction in its kernel $[D,m_v]\le H$ gives $C_v\le X_0$, hence equality since $|C_v/F|=4$.

Thus **in both ranks** some $C_v\le X_0$ and $v\mapsto h_v=[d,m_v]J$ is an isomorphism $V\to H/J$ by projection to $S$ (set $h_0=0$). In particular the $h_v$ are independent of the choice of lifts of $v$ in $M$ since $D'\le J$.

Put $T=A\cap F$, $f=[d,t]$. Then
$$
TH/H=\Delta U\cap2Y_M,\qquad |T/J|=2,\qquad
KH/H=\Delta^2 U+2\Delta U=TH/H .
$$
The first equality uses $H\le A$ and $X_0/H=\Delta U$, and the order follows from the rank on $U$ modulo doubles. For the last equality, $\Delta^2U\le 2Y_M$ by rank-one nilpotence. If $\Delta U$ is cyclic of order four, its doubles already give the required line. If it is elementary, $\Delta Y_M\le\Delta U+2Y_M$ by equality of the two ranks, so $\Delta$ kills $2Y_M$. By orders this is the full kernel on $U$. Consequently $|\Delta^2U|=|\Delta U|/|\Delta U\cap2Y_M|=2$ in this case too. In either case $fH=\Delta(dH)$ generates $\Delta U$ modulo $TH/H$ by the direct sum for $U$, so $fT$ generates $F/T$. We conclude $T=JK$ and $2\le |K|=|K_M|\le4$.

### Exclusion of $|K|=2$ in both ranks

We give the argument of `r10_no/review_2.md` III (lines 85–113) and IV (lines 124–156), using only $X\le X_*$ until the final rank split.

Suppose $|K|=2$. Then $K\cap J=1$, so $[F,D]=[J,N]=1$. Also $L_0=K_M\le J$ is a central line. Thus $F\le D$ is abelian and so is $H$ by transport. They are elementary if $\Delta U$ is elementary and of type $C_4\times C_2^2$ otherwise: in the former case $\Phi(F)\le K\cap J$, in the latter $\Phi(F)=K$. Since $[H,d]\le L_0$, $d^2$ centralizes $H$, so $X_*$ is abelian. Modulo $K$, $F/K$ is central elementary in $N/K$ and is generated by $fK,[H,d]K/K,[H,t]K/K$, using $N=\langle H,F,d,t\rangle$. The last two images span $JK/K$ by orders. The actual commutators therefore generate $J$ since $K\cap J=1$. They are fixed by $M$: conjugation changes $H$ by factors in $J$ central in $N$ and changes $d,t$ by factors in $X_*$ centralizing $H$. Thus $J$ is central elementary in $P$.

Identify $J$ with a binary plane with first axis $L_0$. For $h\in H$, use linear functionals on $H/J$ given by
$$
[h,d]=(a(hJ),0),\qquad [h,t]=(c(hJ),b(hJ)).
$$
Here $b\ne0$ by generation of $J$. For any $u$ lifting $v$ in $M$ write $d^u=dh$, $t^u=tw$ with $hJ=h_v$, $w\in X_*$. Expanding $[dh,tw]$ using the abelian $X_*$ gives
$$
[f,u]=[d,w][h,t],\qquad [d,w]\in L_0.
$$
In particular the second coordinate of $[f,u]$ is $b(h_v)$.

Count rank-four scalar commutator forms as in Lemma 1. On $M/A$, the vectors $dA,fA$ are independent by the direct sum for $U$ and $f\notin T$; they commute and we complete them by two lifts from $V$. The form has rank four precisely when its two rows of pairings with those lifts are independent: the first two vectors are isotropic, so a singular cross block gives a radical vector and an invertible one gives zero radical. For scalars on $H/L_0$ nonzero on $J/L_0$, the second row is $b$ via $v\mapsto h_v$, while the first takes all four values as the scalar varies, since the $h_v$ span. All other scalars have zero second row. Exactly two forms therefore have rank four.

On $W$ use two lifts from $H/J$ followed by $dB,tB$. For a scalar on $F/K$ restricting to $(r,s)$ on $J$, the cross block has columns $ra,rc+sb$, with the value on $fK$ free. For exactly two forms of rank four we need $a\ne0$ and exactly one of $c,c+b$ outside $\langle a\rangle$. Thus $a,b$ are independent.

Consequently $C_M(H)$ maps onto $V$: the action on $H$ is by maps into $L_0$, and its image has order at most two by transport from $N$, where $D$ centralizes $F$ and $t$ changes $F$ by the central line $K$. The action of $d$ is nontrivial, so both actions have order two and multiplying by $d$ adjusts any lift into $C_M(H)$. We have $C_N(F)=D\langle t^2\rangle$ and $[f,t]$ generates $K$ since $F=\langle f,J,K\rangle$.

If $\Delta U$ is elementary then $C_N(F)$ has the abelian subgroup $\langle H,F,d^2,t^2\rangle$ of index two: $[H,d],[H,t]\le J$, $[d,t^2]\le K$ and $J,K$ are central elementary, so the indicated generators commute. Modulo $X_0$, $d^2$ and $t^2$ generate a group of order four ($dX_0$ has order four, $t^4\in F$, $t^2\notin D$), whereas $|C_N(F)/X_0|=8$. Thus the scalar forms of $C_N(F)$ have rank at most two, since they vanish on a hyperplane. But $C_M(H)$ contains $d^2,f$ and the two adjusted lifts. Its derived subgroup is central elementary, contained in $H$. Against those lifts, $d^2$ pairs by $[d^2,u]=[[d,u],d]$, and $f$ by the preceding formula. For a scalar on $H$ extending $(1,s)$ on $J$ the two rows are $a,c'+sb$ for some $c'$ independent of $s$. Some $s$ gives independent rows, since $a,b$ are independent. Since $d^2,f$ commute this gives rank at least four on the centralizer, contradicting transport.

Now suppose $\Delta U$ is cyclic. In rank one, $C_v=F H_v$ with $H_v/J=\langle h_v\rangle$. The nonzero square map $H/J\to L_0$ vanishes on just one line. Since $X_*$ is abelian and $F^2=K$ misses $J$, this gives square orders $2,4,4$, impossible.

In rank two, $f^2=[f,t]$ generates $K$, so $[d,t^2]=f^2[f,t]=1$. Thus $t^2$ centralizes $N$ (use $[H,t]\le J$, $[F,t]\le K$), and $C_N(F)'=[D,D]=[H,d]=L_0$. Hence $C_M(H)'$ has order two. It differs from $L_0$ since $f\in C_M(H)$ pairs with the adjusted lifts by the nonzero second coordinate $b$. But $d^2\in C_M(H)$, and $[d^2,M]\le L_0$ by the square identity. Therefore $d^2$ centralizes $C_M(H)$, and hence $M$ since it commutes with $d$. Expanding $[d^2,u]$ gives $h^2=[h,d]$ for $h=[d,u]$, hence on all of $H$ by linearity on $H/J$. This common map is $a$ in the first axis.

Let $\chi:M\to\mathbb F_2$ describe the action on $H$, so $[h,m]=[h,d]^{\chi(m)}$. In $X_*/J$ the factors $H/J,\langle fJ\rangle,\langle d^2J\rangle$ are independent of orders $4,4,2$ respectively. Since $[X_*,M]\le J$, $m\mapsto[t,m]J$ is additive. Denote its $f$-parity and $d^2$ coordinates by $\rho(m),\ell(m)$. Here $\rho(d)=1$ and $\rho$ kills $X_0$ since $[t,X_0]\le JK$. Also $\ell$ kills $D$.

We have $w_v=[t,g_v]=[t,m_v]$ since $t^2$ centralizes $N$. Inversion by $g_v$ gives $w_v^2\in J$, hence $\rho(m_v)=0$. Thus $\chi(m_v)=(\chi+\rho)(m_v)=:\kappa(v)$ is linear in $v$, since $\chi+\rho$ kills $X_0$ and $d$. Inversion of $[d,g_v]=[d,m_v]$ gives $\kappa(v)=1$ on the two directions where $a(h_v)\ne0$, so it is zero on the third. Write $w_v=h'_v d^{2\ell(v)}z_v$ with $h'_v\in H$, $z_v\in JK$, using $\rho(m_v)=0$. Now $h'_vJ,h_v$ are independent because they project to $\delta_v(tB),\delta_v(dB)$ respectively. Since $d^2$ centralizes $M$ and $JK$ is central elementary, inversion of $w_v$ gives in additive coordinates on $J$
$$
(1+\kappa(v))\,a(h'_vJ)=\ell(v)\,d^4
$$
with the left side in the first axis. The right side is linear and vanishes on two independent directions; on the third the left side is nonzero since $h_v$ lies in $\ker a$ but $h'_vJ$ does not. This contradiction finishes the exclusion of $|K|=2$.

### The order-four layer

It follows that
$$
|K|=|J|=4,\qquad K_M=J,\qquad C:=K\cap J\ \text{has order two}.
$$
We have **not** assumed that $F/J$ and $H/J$ have the same type.

### Lemma 14 (the two central kernel layers)

$K,J$ are elementary and central in $N,M$ respectively, and $F,H$ are abelian.

**Proof.** $T/C$ is central elementary in $P/C$, being a product of two normal lines. On a line with $C_v\le X_0$, $R(G_v)\le T$ since $[F,P]\le JK$, $[H,P]\le J$ and $X_0/T$ is elementary ($F/T$ has order two and $H/J$ is elementary). For $\Phi(R(Y_0))$ and $[R(Y_0),Y_0]$ this gives containment in $C$ on this overgroup and on both kernels. As in Lemma 4, monotonicity, including $\Phi(U_0)\le\Phi(U_2)$ for $U_0\le U_2$ and $R(N)\le R(G_v)$ for every line, implies descent if either rule is nontrivial on $N$. Hence both vanish on the kernels. Now $[H,M]\le J$ central in $M$ implies $H$ abelian and transport gives the rest. $\square$

### Lemma 15 (radical and square transport)

$F/J$ is elementary and $H,F$ are elementary as well.

**Proof.** The commutation into $H/J$ on $M/A$ has $fA$ in its common radical, since $[F,M]\le J$; the vector is nonzero by $T=A\cap F$. The scalar forms form a plane by Lemma 1 and all three nonzero forms have rank two, since a nonzero alternating form with a nontrivial radical on a four-space has rank two. The common radical is exactly a line: two independent forms cannot have the same radical plane, since on the quotient plane there is only one nonzero alternating form. Thus the common radical in $W$ for commutation into $F/K$ is a line too. It lies in $S$, the radical of the form obtained by projection onto $F/T$, since $[H,N]\le J$ and $[d,t]=f$.

The elements killed by doubling in $N/F$ project in $W$ onto **exactly** $S$: the projected subspace has dimension two by type and contains $S$ since $H/J$ is elementary. An isomorphism $M\to N$ carries $fA$ to that common radical line. Thus $fH$ is killed by doubling, since adding a double in either abelianization cannot affect this property. The cyclic alternative for $F/J$ is excluded: there a generator of $F/T$ has order four modulo $J$.

We next show that every $u\in M$ with $u^2\in H$ has $u^2\in J$. Modulo $A$ these elements form a plane, one direction being $fA$. The shifted lifts $m_v$ all have $m_v^2\in F$, since all differences on $N/F$ take values in $X_0\langle d^2\rangle/F$ of exponent two, and $t^4\in F$. Hence $m_v^2H\in T H/H=2Y_M\cap\Delta U$. This is a line disjoint from $2U=\langle d^2H\rangle$ by the direct sum for $U$. The three squares sum to zero modulo $H$: $m_xm_y m_{x+y}$ belongs to $D$, so their sum lies in $2U$ as well. Thus for at least one nonzero $v$, $m_v^2\in J$. Then $fA,m_v A$ span the plane since $A\le D$. Their squares are trivial modulo $J$ and they commute there. Moreover $M/J$ has central elementary derived subgroup, so $A/J$ is central, and $A/J$ is elementary: it is generated by $H/J$ and lifts of $2Y_M$ in $A$, which may be taken as $d^2$ and an element of $T$, whose squares are in $J$ by $d^4\in J$ and the now elementary $F/J$. This proves the assertion for every representative.

Transport gives $u^2\in K$ in $N$ whenever $u^2\in F$. Applying this to $H$ yields $\Phi(H)\le C$ since $H/J$ is elementary. Also $\Phi(F)\le C$ since $F/J$ is now elementary. If nontrivial they coincide with $C$; since $[F,D]\le C$, $\Phi(X_0)=C$. Every $\Phi(C_v)$ contains this line by $F\le C_v$, and one is contained in it by $C_v\le X_0$ on at least one direction. Thus all equal it by isomorphism. This gives descent, proving the lemma. $\square$

### Lemma 16 (the replacement for the square congruence)

$J$ and $K$ are central in $P$.

**Proof.** We have $[d^2,t]=f^2[f,d]\in C$ and $[d^2,X_*]=1$: for $H$ use $[H,d]\le J$ central elementary in $M$, and for $F$ use $[F,d]\le C$. Now $[d^2,m]=[[d,m],d]$ for $m\in M$, and these values lie in $J$. Conjugating this commutator by $t$ leaves it unchanged: $d^2$ changes by a central factor in $C$, $m$ by a factor of $X_*$ which centralizes both $d^2$ and $J$. Since the $[d,m]$ span $H/J$ and $J$ centralizes $d$, this proves $[H,d]$ is fixed by $t$.

Conjugating $[h,d]$ by $t$ now shows $[h,f]=1$ for every $h\in H$: $h$ changes by a factor in $J$, central in $M$, and $[h,d]$ commutes with $f$. Also $[H,T]=1$ since $T=JK$ and $K$ centralizes $N$. Thus $H$ centralizes $X_*$. Conjugating $[h,m]$ by $t$ for arbitrary $m\in M$ similarly fixes it since $[m,t]\in X_*$. Hence $J=K_M=[H,M]$ is central in $P$. Finally $F$ centralizes $X_*$, so $M$ fixes $K=[F,N]$ since it changes $F$ by central factors in $J$ and $N$ by factors in $X_*$. $\square$

### Lemma 17 (the order-four layer is impossible in both ranks)

**Proof.** The subgroup $T=JK$ is central elementary of order eight in $F$, so transport gives a subgroup of order eight in $H$ central in $M$. Thus $C_H(M)$ has order exactly eight by $K_M\ne1$, and contains $J$. For each $v$, $m_v$ centralizes $[d,m_v]$: the inverted element $[d,g_v]$ differs from $[d,m_v]$ by a central element of $K$ since $[d,t^2]\in K$, and $t^2$ centralizes $H$. This uses that $H$ is elementary. For two independent $v$, $h_v$ lies outside $C_H(M)/J$, so $m_v$ centralizes all of $H$. These two $m_v$ together with $d,H,F$ generate $M$. Since $[H,F]=1$, we obtain $K_M=[H,d]$ of order at most two (commutation factors through $H/C_H(M)$), contradicting $|K_M|=4$. $\square$

### Theorem 18 (the lower bound)

Every witness has $|P|\ge8192$.

**Proof.** By round 9 NO Theorem 12 a smaller witness would have order 4096. Round 10 NO Theorem 8 and the order-4096 reductions in §1 leave the two exponent-four abelianization types. Proposition 13 excludes the five-generator type. For the four-generator type §5 excludes the regular action, then $|Q|=8$, then $|K|=2$ for $|Q|=4$. The remaining $|K|=4$ case contradicts Lemma 17. $\square$

## 6. Verification and scope

The order-4096 argument above is deductive and does not require the numerical module screen. The following GAP 4.16.1 checks are local consistency checks, **not** a substitute for the arguments or a search of ambient groups at order 4096. Run each `.g` separately with `gap -q -b` and inspect its output. The time-bounded prefixes depend on the machine; lower bounds below refer to the saved original and verifier runs, not guaranteed future runtimes.

* `revision.g`, `revision.out` (new): for a fixed cyclic quotient of $C_4^2\times C_2^2$, test elementary order-four action subgroups up to conjugacy in the pointwise quotient stabilizer. One regular class fails equal image orders and four plane classes pass, one for each pair $(\operatorname{rank}\delta_v,|\sum_v\eta_vY|)=(1,4),(1,8),(2,4),(2,8)$. Separately, for every marked $U$ with elementary quotient of order four, test cyclic actions up to conjugacy in the pointwise quotient stabilizer. With both ranks one, 128 cases have $|\Delta U|=8$; for $|\Delta U|=4$ and $U/\Delta U$ cyclic, 128 have cyclic and 288 have elementary $\Delta U$. There were 3,328 generator tests for the direct sum and the image of $f$. These are marked counts, not ambient group counts.
* On all groups of orders 16, 32 and 64, `revision.g` chooses one exterior involution per split maximal subgroup. The checks include 2,007 instances of the commutator-and-square generation in (1) with elementary $C_v/F$, 60,848 inversion checks for Lemmas 7 and 11 and 52,464 shifted-square checks with $t^4=1$. **Counterexample to omitting the inverse without the exponent hypothesis:** `RevisionInverse` supplies permutations generating $G=\langle t,g\rangle$ of order 256 with $N$ the normal closure of $t$ of index two, $|g|=2$, $|t|=4$ and $w=[t^2,g]\in N'$ of order four. Then $(gt^{-2})^2=w^{-1}\ne w$. This is a local control, not a witness; in Lemma 10 it is $w_v\in F$ with $F$ elementary that justifies the last equality.
* The relevant round-10 scripts `review2_row9.g`, `review2_row10.g`, `review2_pencils.g` were rerun: 2,520 ordered augmentation pairs, 416 marked products of order 64, 48 scalar-form patterns (24 matching the counts, all giving the centralizer obstruction), and 24 cyclic inversion patterns with zero survivors.
* `small.g`, `small.out`, `v_small.txt`: the counters, in order, are groups entered, central elementary $R$ power-identity groups (abelian derived subgroup), split maximal pairs, intrinsic even-subgroup comparisons, Case-2 markings (including nonisomorphic kernels), elementary $D/F$ and exponent-four $N/F$ markings, double-action tests, shifted exterior lifts, even-line tests and elementary line-triple tests. Orders 16 and 32 were completed. At 64 and 128 the bounded runs entered at least 198 and 31 groups respectively, starting at IDs 1 and 2120. The four orders gave at least 50, 256, 700 and 409 split pairs and 96, 3,328, 20,544 and 19,456 instances of the commutator computation behind (3), retaining also $[w_v,D]$ before it is eliminated. Many small controls have trivial layers.
* `layers.g`, `layers.out`, `v_layers.txt`: all groups of orders 32, 64, 128 and at least 5,936 initial groups at order 256. The counters record groups entered, applicable abelian derived/central elementary $R$ groups, rank-one groups, rank-one square tests, index-two action groups, fixed-commutator tests, intrinsic hyperplane groups with central elementary derived hyperplane subgroup, alternating-rank centralizer tests, diagonal inversions and final one-line counts. The tests include at least 523,424 rank-one square identities and 35 nontrivial one-line checks. Counter 6 is zero: the index-two action plus an exterior element with central square was not realized. This is consistent with, but does not test the noncentral-$J$ contradiction in, the order-two part of Lemma 4.
* `planes.g`, `planes.out`: with one rank-two square-zero difference fixed in dimension five, enumerate all 6,510 possibilities for the other by its image and the two independent coordinate forms annihilating that image. Test commuting equal-rank pairs and invariant marked hyperplanes with faithful restriction: 398 marked pairs, with $(\dim L,\dim S,\operatorname{rank}(pr))$ precisely $(2,2,0),(3,1,1),(3,2,0),(3,3,1)$. The extra plane tests cover 192 ordered independent spanning restricted pairs and 324 scalar hyperplane cases (Lemmas 4, 5, 8–10).
* `regular.g`, `regular.out`: enumerate the equivariant table after the vanishing of $u_i,u,q(h)$, not group extensions. For $m=2,3$ with fixed $Z$ and $m=3$ with moving $Z$ in the chosen basis, respectively 146, 4,728 and 320 spanning tables. In the branch where some $f_i$ lies outside $Z$, after the stated rank filter and decorating with the allowed fixed squares, the equal-dimension cases give 0, 2,304 and 512 triples. All have the three distinct planes and the functional test gives the predicted one-line pattern. The same script checks the radical step in Lemma 15 on 630 ordered pairs of scalar forms and the elementary projection on 256 lifts.

No enumeration of $N$ or of its extensions was performed. No claim is made beyond the lower bound, in particular not that the original question has a negative answer at unrestricted order.

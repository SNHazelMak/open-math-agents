# L6(b): `leaf_O4_equalMixed` — replacing involutions by extremal families

**Partial.** EM-ext-res is closed in full. Both kernel cells remain
open with the additional necessary conditions and splits in §§3–5.

## 1. Scope and notation

I use the reviewed L5 setup. In a minimum witness let $D=M\cap N$,
$P/D=(M/D)\times(N/D)=V\times C_4$, where $V$ is an elementary
plane. The three overgroups are $G_v=N\langle m_v\rangle$ for
$0\ne v\in V$, $m_vD=v$. The elementary centres of $M,N,P$ are
$U,W,R$, with $U,W\le D$, $U\cap W=R$, and $[W:R]=2$.
For $w\in W-R$, put $z_v=[w,m_v]$. These are the three nonidentity
elements of a plane $Z\le R$: $W$ is normal, $W/R$ has order two,
and no line fixes $w$ because its elementary centre is $R$. In
particular $[w,h]=z_v$ for **every** $h\in G_v-N$. Use
$[x,y]=x^{-1}x^y$. The following obstruction uses no restrictions on
the indices of the CD tops or on the paired first exit. In particular it
does not use any identification of transported subgroups of $D$.

## 2. A common-module obstruction

**Lemma.** Suppose $Q\le D$ is elementary abelian and normal in $P$,
$Q\cap(W-R)\ne\varnothing$, and $f(Q)=Q$ for a kernel isomorphism
$f:M\to N$. Suppose on every line there is $h_v\in G_v-N$ with

$$
h_vD=(v,\epsilon_v),\qquad \epsilon_v\in 2C_4,\qquad
[Q,h_v]\le Z .
$$

Then these hypotheses are contradictory. The representatives need not
commute and need not be involutions. The three parities need not agree.
In fact the even-coordinate assumption is redundant, as the proof shows.

**Proof.** Choose such a $Q$ of minimum order, rechoosing $w$ in
$Q\cap(W-R)$, which leaves $z_v$ unchanged. For $Y\le P$ write
$\Gamma_Y$ for its image acting on $Q$. The kernel isomorphism
conjugates $\Gamma_M$ to $\Gamma_N$ via its restriction to $Q$.
The common subgroup $\Gamma_D$ has index **four** in $\Gamma_M$:
the action on $w$ already distinguishes the four cosets. Thus it
also has index four in $\Gamma_N$, with quotient cyclic of order four.
Consequently the action of $P$ modulo $\Gamma_D$ is faithful on
$P/D$: any element acting trivially on $Q$ fixes $w$, hence lies
in $N$, then in $D$.

Let $\mathcal R$ be the subgroup of $\Gamma_P$ acting trivially
modulo $Q\cap R$. It is elementary abelian: every such action on $Q$
is $1+A$ with image of $A$ in the pointwise fixed space $Q\cap R$,
so all products of two such differences vanish. All three $h_v$
act in $\mathcal R$. For $Y=M,N$ let $\mathcal A_Y$ be the subgroup
of $\Gamma_Y$ acting trivially modulo its own fixed space $C_Q(Y)$.
Again these are elementary abelian; they have equal orders by $f$.
We have $C_Q(N)=Q\cap W$ and $\Gamma_Y\cap\mathcal R\le\mathcal A_Y$.

I claim $\mathcal A_N\not\subseteq\mathcal R$. Otherwise
$\mathcal A_N=\Gamma_N\cap\mathcal R$. Project $\mathcal R$ modulo
$\Gamma_D$ to a subspace $S\le V\times 2C_4$ (its exponent divides
two, which also proves the assertion about odd coordinates). This projects onto
$V$, and, writing $s=|S\cap 2C_4|\in\{1,2\}$, one has

$$
 |S\cap V|\ \ge\ |S|/2=2s.
$$

For either kernel $Y$ the order of $\Gamma_Y\cap\mathcal R$ is
$|\Gamma_D\cap\mathcal R|$ times the order of the intersection of
$S$ with the corresponding axis (the preimages of the axes in
$\Gamma_P$ are exactly the two kernel images). Thus
$|\mathcal A_M|\ge2|\mathcal A_N|$, a contradiction. This argument
also handles $S$ the graph of a nontrivial character of $V$.

There are therefore $n\in N,q\in Q$ with $[q,n]\in W-R$. Put
$Q'=[Q,N]$. This is normal in $P$, so commutation of $[q,n]$ with
the three $h_v$ gives $Z\le Q'$. As $P=\langle N,h_v:v\ne0\rangle$,
the hypothesis on the three actions now gives $[Q,P]=Q'$. Thus
$[Q,M]\le Q'$, and equality holds by applying $f$. In particular
$f(Q')=Q'$, $Q'$ still meets $W-R$, and the same representatives
work on $Q'$. But $Q'<Q$: the dual of the nonzero elementary $Q$
has a nonzero $N$-fixed character by orbit counting, annihilating
$[Q,N]$. This contradicts the choice of $Q$. $\square$

## 3. The maximum elementary test

Write $\mathcal A(Y)$ for **all** elementary abelian subgroups of
largest order in $Y$ and $a_1(Y)$ for that order, not its logarithm.

**Theorem.** Some $A\in\mathcal A(M)$ is not contained in $D$, and
likewise for $N$.

Suppose all maximizers of one kernel were in $D$. Its maximum
and family are then those of $D$; isomorphism gives the same maximum
and family cardinality for the other kernel. Since every maximizer of
$D$ belongs to the latter family, the two families coincide as actual
sets. Write $Q$ for their intersection. It is normal in $P$ and
$f(Q)=Q$. Also $W\le Q$ by adjoining $W\le\Omega_1 Z(D)$ to any
maximizer of $D$.

On a line, an elementary abelian $A\not\le N$ misses $w$ and
$(A\cap N)\langle w\rangle$ is elementary abelian in $N$ of the
same order. Consequently $a_1(G_v)=a_1(N)$. If one line has no
exterior maximizer, the three isomorphic lines all have exactly
$|\mathcal A(N)|$ maximizers, hence the very same family as $N$.
The common nontrivial intersection $Q\le D$ descends by F13, impossible.

Thus on each line take an exterior maximizer $A$ and
$h_v\in A-N$. Its image in $C_4$ lies in $2C_4$ since it is an
involution. The replacement $(A\cap N)\langle w\rangle$ contains
$Q$; $h_v$ centralizes the first factor and has commutator $z_v$
with $w$. Hence $[Q,h_v]=\langle z_v\rangle$. Section 2 gives the
contradiction. $\square$

**Application.** This closes **all of EM-ext-res**: $d_0=0$ means
all involutions of $N$ belong to $D$ (odd cosets cannot contain
involutions), contrary to the theorem. In **both** kernel cells it
also closes every row where the involutions of $N-D$ all miss
maximum elementary subgroups, and symmetrically for $M-D$. This
is stronger than asking merely for exterior involutions. No normal-copy
assumption on $T(D)$ is required.

### The same test at every square bound

More generally, fix any isomorphism-closed class $\mathcal B$ of
abelian 2-groups containing the trivial group and closed under
subgroups. Maximize $|A|$ over abelian $A$ with $A^2\in\mathcal B$,
where $A^2$ denotes the subgroup of squares. The conclusion of §3
holds for every such choice, in particular every bound $|A^2|\le k$,
every exponent bound and the unrestricted abelian maximum. Indeed
adjoining central involutions and replacing $A$ by
$(A\cap N)\langle w\rangle$ preserves admissibility: the new squares
are a subgroup of the old squares. Use the involutions including
identity in the common intersection for $Q$. Exterior maximizing
elements might now be odd, but §2 showed the parity assumption
redundant. This gives a simultaneous collection of filters, not a
claim that one escaping subgroup realizes all the optima.

## 4. A second cut on both kernel cells

Write $T(Y)$ for the group generated by involutions, and set

$$
V_Y=\Omega_1 Z(T(Y)),\qquad K_0=V_D.
$$

Thus $V_Y$ consists precisely of the elements of square one in $Y$
centralizing every involution of $Y$. From now on $d_0>0$, so an
involution in $M-D$ exists by equality of the kernel counts. I claim

$$
 U\le V_M\le K_0,\quad UW\le V_N\le K_0,\quad
 V_M\cap W=R,\qquad |K_0|\ge 2|V_N|\ge 2|UW|.
 \tag{1}
$$

Every element of $V_M$ commutes with $w\in T(D)$, hence belongs to
$D$ and so to $K_0$. The exterior involution of $M$ rules out
$w\in V_M$. All involutions of $N$ are even, hence commute with $U$:
an odd generator $t$ acts on $U$ by adding a central involution to
$u\in U-R$, so $t^2$ fixes $U$. If $x\in V_N-D$, then $xD$ is the
unique element of order two in $N/D$. Every other exterior involution
of $N$ commutes with $x$, so is $x$ times an involution (or the
identity) of $D$. Consequently $T(N)=T(D)\times\langle x\rangle$
and $|V_N|=2|K_0|$, contradicting $|V_M|=|V_N|$. Thus $V_N\le K_0$;
the strict inclusion $V_M<K_0$ gives (1).

**In particular the entire region $K_0=UW$ dies**, even if many
involutions occur on all three lines. Also the elementary rank of
$D$ must exceed that of $UW$.

Here is a stronger orientation constraint for the boundary of (1),
in fact whenever $V_N=UW$. For a line $G$ we have $V_G\le V_N$:
its elements commute with $w$, hence lie in $N$. As all involutions
are even, $U\le V_G$. By §3 and the equality of exterior counts,
every line has an exterior involution, so $V_G=U$.
Choose $t\in J$ odd and $u\in U-R$, put
$z=[u,t]$, and let $x=f^{-1}(u)$ for a kernel isomorphism $f$.
Then

$$
 V_M=U\langle x\rangle,\quad x\in X,\quad
 [x,F]=[x,M]=\langle z_0\rangle,\quad
 1\ne z_0\in R,\quad z_0\ne z .
 \tag{2}
$$

Here $H,J$ are the CD tops of $M,N$, $F=H\cap D$, $X=H\cap J$,
and $B=Z(H), C=Z(J)$ as in L5. Indeed $f(U)=W$ and
$f(V_M)=UW$. The class-size-two transport from L5 §1 applies:
$x\in H$ has class size two there, whereas $H-X$ moves $C$ with
fixed index at least four. Furthermore $C_P(F)=BW$, and elements
of $BW-B$ have class size four in $H$, so $F$ moves $x$.
Since $[V_M,M]=f^{-1}([UW,N])$ has order two and is normal in
$P$, its generator $z_0$ lies in $R$. If $z_0=z$, the rule
$Y\mapsto[V_Y,Y]$ would give the very same nontrivial subgroup
on $M,N$ and all three lines ($[U,G]=\langle z\rangle$), forbidden
by descent. This proves (2).

At $[K_0:UW]=2$ we necessarily have $V_N=UW$ and
$K_0=UW\langle x\rangle$. In particular $K_0\le X$ and
$[K_0,D]=\langle z_0\rangle$. The odd generator acts on $x$ by
adding some element of $U$ since $V_M/U$ has order two. Hence
$[x,t^2]\in\langle z\rangle$. As $K_0$ is centralized by $T(D)$,
an exterior involution $t^2 d$ of $N$ must occur with
$[x,t^2d]\ne1$; otherwise $x\in V_N$. The commutator is one of
$z,z_0,zz_0$. Finally every line isomorphism must preserve the
actual even subgroup in its domain and target, since it is
$C_G(V_G)=C_G(U)$, not just a chosen index-two subgroup.

## 5. Exhaustive residual predicates

The leaf is **not closed**. Keep the reviewed L5 restrictions, including
$a\ge4$, $L/X$ noncyclic, $4\le p\le 2a$, the actual paired exits,
and $J_2/X$ elementary for $a=4$ (here $L=J\cap D$). Remove
EM-ext-res entirely. In both EM-ker-conf ($T(H)\le F$, $\mu\ge4$,
paired $y$ centralizing $\Omega_1(E)$) and EM-ker-mov
($T(H)\not\le F$), require (1), (2) when applicable, and the
simultaneous tests of §3. The remaining rows in each can be split
as follows, writing $m=a_1(D)$:

* **Equal, line:** $a_1(N)=m$ and at least one maximum elementary
  subgroup of $M$ has image of order two in $V$.
* **Equal, plane only:** $a_1(N)=m$ and every maximum elementary
  subgroup of $M$ outside $D$ projects onto $V$; at least one exists.
* **Double:** $a_1(N)=2m$. Every maximum elementary subgroup
  of $N$ has trace of order $m$ in $D$, and every maximum one of
  $M$ projects onto $V$, with trace of order $m/2$. Adjoining $w$ to
  this trace gives a maximum elementary subgroup of $D$.

Indeed elementary subgroups of $N$ project to at most a line, and
any exterior elementary subgroup of $M$ misses $w$, so its trace
has order at most $m/2$. These facts and §3 prove exhaustiveness.
The rows are necessary conditions only; I do not claim realizability.

## 6. Local GAP checks

`leaf_O4_equalMixed_b_check.g` ran on GAP 4.16.1 without an assertion
failure. These are local screens, **not** examples of the full leaf.

* Orders 8, 16, 32 and every nineteenth group of order 64:
  177 moving-centre marking/square-bound pairs, 136 with exterior
  maximizers, 769 replacements (214 chosen exterior elements of order
  greater than two); two tested intersections strictly larger than
  the elementary centre of the index-two subgroup.
* Four binary action models on a space of order 128, each with the
  four graph parities, gave 19 steps: 3 action-order cuts, 10
  fixed-output-order cuts, 6 forced noncentral outputs in $W$,
  3 span cuts and 3 strict recursions. These check the intermediate
  implications under equality of the corresponding orders; no full
  kernel isomorphism is assumed in this test.
* Orders 8, 16, 32 and every fifth group of order 64: 267 cyclic
  order-four quotient markings, 232 with exterior involutions,
  205 with an escaping elementary centre of the involution subgroup.
  The common-interior identity and the direct-product implication
  used in (1) passed.

# MO 163306, round 7, NO track: draft 1

**Status: no complete proof, and no witness found. I do not claim the question is solved.**

This draft proves structural results in two sub-regions and one general centre lemma. All of them are computer-free.
GAP sanity checks were run on every Case-2 configuration with $M\cong N$ (by `IdGroup`) at orders 32, 64 and 128. That
is 6,644 configurations, and the order-128 pass completed. The script is `check_r7.g` and the log is `check_r7.out`.

1. **Lemma 1 (centres).** In a witness, $Z(G_v)=C_{Z(N)}(u_v)$, $Z(P)=Z(N)^{Q}=Z(M)^{\langle t\rangle}=Z(M)\cap Z(N)$,
   and $Z(K)=C_{Z(M)}(t^2)$. So the three centres $Z(G_v)$ are the fixed-point subgroups of the three involutions of
   $Q=P/N\cong C_2^2$ acting on the abelian group $Z(N)$. They are pairwise isomorphic, and any two of them meet in
   $Z(P)\le D$.
2. **Lemma 3 (action trichotomy).** Let $\nu$ be the number of lines $v$ that act trivially on $N^{ab}$. Then a
   witness has $\nu\in\{0,3\}$. GAP: $\nu=2$ never occurs in any configuration, and $\nu=1$ occurs only in
   non-witnesses.
3. **Theorem 5 (the trivial-action case $\nu=3$).** A witness in this case satisfies all of the following:
   - $[N,P]\le N'$, $P'=M'N'$ and $|P':N'|=|P':M'|=2$;
   - $G_v'=N'$ for all $v$, and $K'=M'$;
   - $J=M'\cap N'$ has index 2 in both $M'$ and $N'$;
   - every $H_v'\le J$, and $D/J=Z(M/J)$. So $D$ is recovered from $J$ inside $M$, and $M/J$ is a central extension
     of $C_2^2$ with derived subgroup of order 2;
   - the squaring defect satisfies $s(v+w)=s(v)+s(w)+c$ with $c=[x,y]N'\ne0$.

   GAP: in all 3,664 configurations with $\nu=3$ there are no failures. Only 8 of them have $M'\ne N'$, and in all 8
   the three $G_v$ are pairwise non-isomorphic.
4. **Descent data.** In all 6,644 configurations the three groups $H_v=M\cap G_v$ split $2+1$; they are never all
   isomorphic and never all distinct. A minimal witness must break this pattern: by the round-6 descent theorem its
   $H_v$ are not all isomorphic, so they must be pairwise distinct, or split $2+1$ while the $G_v$ do not.
5. **Not achieved.** I have no full disproof of the trivial-action case, no progress on (b) for $|M'|\ge16$, no
   progress on Conjecture 6, and no YES candidates.

Notation (CONTEXT.md, Case 2): $P=MN$, $D=M\cap N$, $P/D\cong C_4\times C_2^2$, $N=D\langle t\rangle$, $M=D\langle x,y\rangle$.
Put $Q=P/N\cong M/D$ and write $F=N'$, $H=M'$, $J=H\cap F$, $X=P'$ and $K=M\langle t^2\rangle=M\Phi(P)$. For a line
$v\in Q$ with lift $u=u_v\in M$, put $G_v=N\langle u\rangle$ and $H_v=M\cap G_v=D\langle u\rangle$. All commutators are
$[a,b]=a^{-1}b^{-1}ab$.

## 1. Centres

### Lemma 1
Let $(P,M,N)$ be a Case-2 triple with $C_P(N)=Z(N)$ and $C_P(M)=Z(M)$. Every witness satisfies these two equalities
(round 6, CONTEXT.md). Then:

1. $Z(G_v)=C_{Z(N)}(u_v)$ for each line $v$;
2. $Z(P)=Z(M)\cap Z(N)$, and this group is the fixed-point group $Z(N)^Q$ and also $Z(M)^{\langle t\rangle}$;
3. $Z(K)=C_{Z(M)}(t^2)$;
4. $Z(G_v)\cap Z(G_w)=Z(P)$ for $v\ne w$.

*Proof.*

1. $N\le G_v$, so $Z(G_v)\le C_P(N)=Z(N)$. Since $G_v=N\langle u_v\rangle$, an element of $Z(N)$ is central in $G_v$
   if and only if it commutes with $u_v$.
2. $Z(P)\le C_P(N)\cap C_P(M)=Z(N)\cap Z(M)$. Conversely, an element of $Z(M)\cap Z(N)$ centralises $MN=P$. Next,
   $N$ acts trivially on the abelian group $Z(N)$, so $P$ acts through $Q$, and $Z(P)=C_{Z(N)}(P)=Z(N)^Q$. In the
   same way, $M$ acts trivially on $Z(M)$, and $P=M\langle t\rangle$ gives $Z(P)=Z(M)^{\langle t\rangle}$.
3. $M\le K$, so $Z(K)\le C_P(M)=Z(M)$, and $K=M\langle t^2\rangle$.
4. Any two of $u_v$, $u_w$, $u_vu_w$ generate $Q$. So $C_{Z(N)}(u_v)\cap C_{Z(N)}(u_w)=Z(N)^Q=Z(P)$. $\square$

**Corollary 2.** In a witness, the three fixed-point groups $Z(N)^{v}$ ($v\in Q^\#$) are pairwise isomorphic, any
two of them meet in $Z(P)$, and $Z(P)\le D$.

*Proof.* The first two claims follow from Lemma 1 and $G_1\cong G_2\cong G_3$. For the last,
$Z(P)\le Z(M)\cap Z(N)\le M\cap N=D$. This is stronger than the round-6 statement $\Omega_1(Z(P))\le D$, and it holds
as soon as $C_P(N)=Z(N)$ and $C_P(M)=Z(M)$. $\square$

GAP (`check_r7.out`): items 1 and 2 were checked on the 20 configurations (orders $\le128$) where both centraliser
equalities hold. There were no failures.

## 2. Action of $Q$ on $N^{ab}$

### Lemma 3 (abelianisation; round 1 (D) made explicit)
Write $B=N/N'$, on which $Q$ acts by conjugation. For each line $v$:

1. $G_v'=N'[N,u_v]$;
2. $|G_v^{ab}|=2\,|C_B(v)|$;
3. $G_v'=N'$ if and only if $v$ acts trivially on $B$.

Consequently a witness has $|C_B(v)|$ independent of $v$. The number $\nu$ of lines that act trivially on $B$ is
therefore $0$ or $3$.

*Proof.*

1. Put $L=N'[N,u]$. Conjugation by $u$ maps $[n,u]$ to $[n^u,u]$, and conjugation by $n'\in N$ maps $[n,u]$ to
   $[n,u]\,[[n,u],n']\in[N,u]N'$. So $L\trianglelefteq G_v$. In $G_v/L$ the image of $N$ is abelian and is
   centralised by $u$, so $G_v/L$ is abelian, and $G_v'\le L\le G_v'$.
2. $|G_v^{ab}|=|G_v:N|\,|N:G_v'|=2\,|B:(v-1)B|=2\,|\ker(v-1)|$, since $B$ is finite abelian.
3. This is item 1.

For the consequence: if $\nu\in\{1,2\}$, then some $v$ has $C_B(v)=B$ and some $w$ has $C_B(w)<B$, so
$|G_v^{ab}|\ne|G_w^{ab}|$. $\square$

GAP: item 3 holds in all 6,644 configurations. The distribution of $\nu$ is $\nu=0$: 512, $\nu=1$: 2,468, $\nu=3$:
3,664. The value $\nu=2$ never occurs. That is a general fact: the trivially acting $v$ together with $0$ form a
subgroup of $Q$, so $\nu\in\{0,1,3\}$.

### Lemma 4 (central quotient)
If $[N,P]\le N'$, then $|P'N':N'|\le2$, and $P'N'=N'\langle[x,y]\rangle$.

*Proof.* In $\bar P=P/N'$ the image of $N$ is central, and $\bar P/\bar N\cong C_2^2$ is abelian. So $\bar P$ has
class $\le2$, and the commutator map is bi-multiplicative on $\bar P/\bar N=\langle\bar x,\bar y\rangle$ and
alternating. Hence $\bar P'=\langle[\bar x,\bar y]\rangle$, and $[\bar x,\bar y]^2=[\bar x^2,\bar y]=1$, because
$x^2\in D\le N$. $\square$

## 3. The trivial-action case $\nu=3$

### Theorem 5
Let $(P,M,N)$ be a witness in which $Q$ acts trivially on $N^{ab}$. Then:

1. $[N,P]\le F$, $X=P'=HF$, and $|X:F|=|X:H|=2$. Hence $|J|=|F|/2$, and $[x,y]\notin F$.
2. $G_v'=F$ for all three $v$.
3. $[M,t]\le F$, $t^2$ acts trivially on $M^{ab}$, and $K'=H$. So $|K^{ab}|=|G_v^{ab}|=|P^{ab}|=2|N^{ab}|$.
4. $H_v'\le J$ for every $v$, $[D,M]D'\le J$, and $Z(M/J)=D/J$. Thus $M/J$ is nonabelian with
   $|(M/J)'|=2$ and $|M/J:Z(M/J)|=4$. Transporting by an isomorphism $\varphi:M\to N$: the subgroup
   $J^\ast=\varphi(J)$ has index 2 in $F$, and $Z(N/J^\ast)=\varphi(D)/J^\ast$.
5. (Squaring defect.) For $v\in Q$ let $s(v)\in B/2B$ be the class of $u_v^2N'$. It does not depend on the lift.
   For $v\ne w$, both nonzero, $s(v+w)=s(v)+s(w)+\bar c$, where $c=[x,y]N'$ is an element of order 2 of $B$.
   Moreover $d(G_v)=1+\dim_{\mathbb F_2}B/(2B+\langle s(v)\rangle)$, so in a witness either all three $s(v)$ lie in
   $2B$ or none does.

*Proof.*

1. $[N,P]\le F$ is the hypothesis. Lemma 4 gives $|XF:F|\le2$, and $X\ge F$, so $|X:F|\le2$. Round 1 Theorem B
   ($|M'|=|N'|<|P'|$) forces $|X:F|=2$. Hence $|X|=2|F|=2|H|$. Also $X=HF[M,N]$, and
   $[M,N]\le[P,N]\le F$, so $X=HF$. If $H=F$, then $X=F$, which contradicts Theorem B. So $H\ne F$,
   $|HF|=|H||F|/|J|$ gives $|J|=|F|/2$, and $X=F\langle[x,y]\rangle$ (Lemma 4) gives $[x,y]\notin F$.
2. This is Lemma 3(3).
3. $t\in N$, so $[M,t]\le[P,N]\le F\le X$. Put $A=M^{ab}$. Then $(t-1)A$ is the image of $[M,t]$, and it lies in
   $XH/H=X/H$, which has order 2. The element $t$ acts on the 2-group $A$ as an automorphism of 2-power order, so
   $(t-1)$ is nilpotent on $A$. A nilpotent operator maps a subgroup of order $\le2$ that it stabilises to $0$, so
   $(t-1)^2A=0$. Now $t^2-1=(t-1)^2+2(t-1)$, and $2(t-1)A\le2(X/H)=0$, so $t^2$ acts trivially on $A$. As in
   Lemma 3(1), $K'=H[M,t^2]=H$. The orders follow from Lemma 3(2) and from $|P^{ab}|=|P|/|X|=4|N|/(2|F|)$.
4. $H_v\le M\cap G_v$, so $H_v'\le H\cap G_v'=H\cap F=J$. Since $D\le H_v$, we get $D'\le J$ and
   $[D,u_v]\le J$ for every $v$. $J=M'\cap N'$ is normal in $P$, and $M=D\langle x,y\rangle$, so $[D,M]\le J$ by
   the commutator identities. Hence $D/J\le Z(M/J)$. Now $M'\not\le J$, because $|H:J|=2$. If
   $|M/J:Z(M/J)|\le2$, then $M/J$ would be central-by-cyclic, hence abelian. So $Z(M/J)$ has index exactly 4
   and contains $D/J$, which also has index 4. Therefore $Z(M/J)=D/J$, and $(M/J)'=H/J$ has order 2. The statement
   about $\varphi$ is transport of structure.
5. For $n\in N$: $(un)^2=u^2\,n^u n\equiv u^2n^2\pmod{N'}$, because $[n,u]\in N'$. So $s(v)$ is well defined in
   $B/2B$. Let $u,u'$ lift independent lines. Then $(uu')^2=u^2\cdot u'[u',u]u'=u^2u'^2[u',u]^{u'}$. By the
   bilinearity in the proof of Lemma 4, $[u',u]\equiv[x,y]\pmod F$. The element $[u',u]$ lies in $X\le N$, so it is
   fixed by conjugation modulo $F$. Hence $(uu')^2\equiv u^2u'^2[x,y]\pmod F$. Here $c=[x,y]F$ has order 2
   (Lemma 4) and is nonzero (item 1). The formula for $d(G_v)$ comes from
   $G_v/\Phi(G_v)\cong C_2\times B/(2B+\langle s(v)\rangle)$: $\Phi(G_v)=G_v^2G_v'$, $G_v'=F$, and
   $G_v^2N'/N'$ is generated by $2B$ and $s(v)$, since $(nu)^2\equiv n^2u^2$. In a witness the $d(G_v)$ are
   equal. $\square$

**GAP (`check_r7.out`).** Across all 3,664 configurations with $\nu=3$ (orders 32–128), there are no failures of
$|X:F|\le2$ (Lemma 4), of $H_v'\le J$, or (when $M'\ne N'$) of $K'=M'$. The case $M'\ne N'$, which is the only
case compatible with Theorem B, occurs in exactly **8** configurations, all at order 128. In all 8 the three
$G_v$ are pairwise non-isomorphic (pattern $1+1+1$). In the other 3,656 configurations $M'=N'$, and the $G_v$ split
$2+1$.

**What would close $\nu=3$.** Item 4 makes $D$ canonical given $J$: $D=\pi^{-1}Z(M/J)$. If $J$ could be defined
intrinsically in $M$, $N$ and in each $G_v$, the descent lemma (round 2, Lemma 10) would apply to $J$. In $P/J$ we
would have $|M'J/J|=2$, contradicting Theorem 11 ($|N'|\ne2$). In $G_v$ the natural candidates are
$[G_v',G_v]G_v'^2$ and $\gamma_3(G_v)$. I have not proved that either equals $J$, and $[F,N]\le J$ is itself
unproved. This is the precise gap.

## 4. Descent data and the minimal witness (focus (a))

### Proposition 6 (what minimality forces)
Let $(P,M,N)$ be a witness of minimal order. Then:

- the $H_v$ are not all isomorphic (round 6, YES Theorem 8);
- every Case-2 triple $(P^\ast,M^\ast,N^\ast)$ with $M^\ast\cong N^\ast$ and $|P^\ast|<|P|$ has $G^\ast_v$ not all
  isomorphic (definition of minimality).

*Proof.* Immediate from the cited theorem and the definition. $\square$

The pre-witness $(N,D,\varphi(D))$ has order $|P|/4$ and isomorphic kernels, and its three overgroups are the
$\varphi(H_v)$. Proposition 6 says only that its overgroups are not all isomorphic. This is the same information as
the first point, and it gives no contradiction by itself.

**Data.** In all 6,644 configurations at orders $\le128$, the $H_v$ split exactly $2+1$. In 5,996 of them the $G_v$
also split $2+1$, and in the other 648 the $G_v$ are pairwise non-isomorphic. The $H_v$ are never all isomorphic
and never pairwise non-isomorphic. A minimal witness would need all three $G_v$ isomorphic while its $H_v$ split
$2+1$ or $1+1+1$. **Neither combination is excluded by any proved result.** The
"cycling symmetry or isomorphic $H_v$" dichotomy requested in focus (a) is not proved. I found no argument that
transports the isomorphisms $G_v\cong G_w$, which need not preserve $N$, to the $H_v$.

## 5. Status of the other foci

- **(b)** $d(M')=2$ with $\Phi(M')\ne\Phi(N')$ or $\Phi(M')$ noncyclic, $|M'|\ge16$: no progress. Lemma 1 and
  Theorem 5 are independent of $d(M')$.
- **(c)** Conjecture 6 with $J\ne1$: no progress.
- **(d)** Lemma 3 and Theorem 5 are the abelianisation/rank part of this focus. They reduce the abelianisation
  constraint to two cases: $Q$ acts on $N^{ab}$ faithfully with equal fixed-point orders ($\nu=0$), or trivially
  ($\nu=3$, Theorem 5).
- **YES track:** not attempted in this NO draft. No evaluator scores.

## 6. Proved / missing

**Proved (computer-free):** Lemma 1, Corollary 2 (in particular $Z(P)\le D$), Lemma 3, Lemma 4, Theorem 5 and
Proposition 6. They rely only on CONTEXT.md facts: Theorem B, $C_P(N)=Z(N)$ and $C_P(M)=Z(M)$.

**Checked in GAP:** every lemma above, on all 6,644 Case-2 configurations with $M\cong N$ at orders 32–128
(`check_r7.g`, `check_r7.out`). Corollary 2 and Lemma 1 were checked only on the 20 configurations where the
centraliser hypotheses hold.

**Missing:**

- an intrinsic definition of $J$ in the $G_v$ (this would close $\nu=3$);
- any handle on the faithful case $\nu=0$;
- the minimal-witness dichotomy of focus (a).

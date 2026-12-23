# Lnd3a: no NDL over any finite base once one level has a "derived-trivial, centre-trivial" section

Role: REVISER. Extends Lnp2 (no NDL over class-two bases) to all finite
bases $Q$. **Status: partial, revised.** Theorem (A)–(C) is unchanged
and correct. The draft's check-5 discussion falsely called two outputs
nondirect; those covers are direct via another section. The optional
elementary-rank sketch is omitted. Check 1 is reported from the saved
log, not from the intermediate 210-case prefix.

Every step of Lnp2 except one works for arbitrary finite $Q$. The
exception is Lnp2's construction of a first section whose action kills
$Q'$, which uses $Q'\le Z(Q)$. Below, that construction is replaced by
an explicit hypothesis (H). (H) propagates along $T_Q$ for **every**
finite $Q$. So a single (H)-level anywhere in a periodic orbit forces
the whole orbit to be direct. What remains open is the existence of an
(H)-level in an NDL over a base of class $\ge3$.

## Claim

Conventions: $[a,b]=aba^{-1}b^{-1}$ and $c_q(x)=qxq^{-1}$.

- **Cover.** Let $Q$ be an arbitrary finite group. A *cover* is a
  surjective homomorphism $\pi:P\to Q$ from a finite group, with
  kernel $N=\ker\pi$.
- **Successor.** The successor is
  $T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}P:\ \pi f=c_q\pi\}$,
  with projection $(q,f)\mapsto q$. Its kernel is identified with
  $R(P)=\{f\in\operatorname{Aut}P:\pi f=\pi\}$.
- **Direct.** A cover is *direct* if $P\cong Q\times N$ over $Q$,
  equivalently if it has a homomorphic section $s$ with $[s(Q),N]=1$.
  Directness is existence of some such section. A particular section
  may fail to centralize $N$ even when another section does.
- **Property (H).** A cover has (H) if it has a homomorphic section
  $s:Q\to P$ ($\pi s=\mathrm{id}$) with
  $$[s(Q'),N]=1\quad\text{and}\quad [s(Q),Z(N)]=1,$$
  that is, the conjugation action $\alpha:Q\to\operatorname{Aut}N$,
  $\alpha_x=c_{s(x)}|_N$, kills $Q'$ and fixes $Z(N)$ pointwise.
  Equivalently: $\alpha(Q)$ is abelian and $Z(N)\le Z(P)$.

**Theorem (Lnd3a).** Let $Q$ be any finite group.

**(A) Propagation.** Suppose $\pi:P\to Q$ has (H) via $s$. Then:
- $\psi_q(n\,s(x))=n\,s(qxq^{-1})$ ($n\in N$, $x\in Q$) defines
  automorphisms of $P$, and $s^+(q)=(q,\psi_q)$ is a homomorphic
  section of $T_Q(P)$.
- Every $u\in R(P)$ fixes $s(\gamma_3(Q))$ pointwise, where
  $\gamma_3(Q)=[Q,Q']$.
- $T_Q(P)$ has (H) via $s^+$.
- $u\in R(P)$ commutes with all $\psi_q$ iff $u$ fixes $s(Q')$
  pointwise.

**(B) Local strict inequality.** This part is class-free and does not
need $\alpha(Q')=1$. Let $s$ be a homomorphic section with
$C:=Z(N)\le Z(P)$, and put $F=C_N(s(Q))$. Let $J\trianglelefteq N$
with $J\le F$ satisfy

$$t\in N,\ [t,F]\le J\ \Rightarrow\ t\in F.\tag{1}$$

For $B\le N$ and $g\in R(P)$ put $r_B(g)=|\{g(b)b^{-1}C:b\in B\}|$.
If $g\in R(P)$ moves some element of $s(Q')$, then there exist
$\epsilon=\pm1$ and $x\in Q$ with
$t=g^\epsilon(s(x))s(x)^{-1}\notin F$. For every such $t$,
$$|\{[t,j]:j\in J\}|\le r_J(g)<r_N(g).\tag{2}$$

**(C) Global.** Let $P_0,P_1=T_Q(P_0),P_2,\dots$ be the orbit, and
suppose it is periodic: $P_L\cong P_0$ over $Q$ for some $L\ge1$. If
some level $P_k$ has (H), then every $P_i$ is direct. In particular
an NDL (a periodic orbit of nondirect covers) over any finite $Q$ has
**no** level with property (H).

If $Q'\le Z(Q)$, the second successor admits a homomorphic section
killing $Q'$, and the third successor has (H). Thus every periodic
orbit over a class-two base is direct, which is Lnp2.

**Lean-ready form of (C).** Use `π : P →* Q` with
`Function.Surjective π`, `s : Q →* P` with `Function.LeftInverse π s`,
`N := π.ker`, `commutator Q`, `Subgroup.center`, `MulAut`,
`MulAut.conj`, `Set.ncard`. Then: (periodic orbit) ∧ (∃ k, level k
has `s` with `∀ z ∈ commutator Q, ∀ n ∈ N, s z * n = n * s z` and
`∀ x, ∀ c ∈ Subgroup.center N, s x * c = c * s x`) ∧ (some level
nondirect) → False.

## Proof

Fix $P$, $\pi$, $N$, a homomorphic section $s$ and $\alpha_x=c_{s(x)}|_N$.
Every element of $P$ is uniquely $n\,s(x)$. For $u\in R(P)$ write
$u(s(x))=b_u(x)s(x)$ with $b_u(x)\in N$. From $u(s(xy))=u(s(x))u(s(y))$:
$$b_u(xy)=b_u(x)\,\alpha_x(b_u(y)).\tag{4}$$

### 1. The twisted section (needs only $\alpha(Q')=1$)

**$\psi_q$ is an automorphism.** We have
$\psi_q(n s(x)\,m s(y))=\psi_q(n\alpha_x(m)s(xy))=n\alpha_x(m)s(qxyq^{-1})$
and
$\psi_q(ns(x))\psi_q(ms(y))=n\,\alpha_{qxq^{-1}}(m)\,s(qxyq^{-1})$.
These agree because $\alpha_{qxq^{-1}}=\alpha_q\alpha_x\alpha_q^{-1}=\alpha_x$,
since $\alpha(Q)\cong Q/\ker\alpha$ is abelian when $\alpha(Q')=1$.
Moreover $\psi_q\psi_r=\psi_{qr}$ and $\psi_1=\mathrm{id}$, so each
$\psi_q$ is bijective. Also $\pi\psi_q(ns(x))=qxq^{-1}=c_q\pi(ns(x))$.
Hence $(q,\psi_q)\in T_Q(P)$, and $s^+:q\mapsto(q,\psi_q)$ is a
homomorphic section of the successor.

**Criterion (3).** Let $u\in R(P)$. The automorphisms $\psi_q u$ and
$u\psi_q$ agree on $N$, since $\psi_q$ fixes $N$ pointwise and $u$
preserves $N$. On $s(x)$, write $s(qxq^{-1})=s([q,x])s(x)$. Then
$\psi_q u(s(x))=b_u(x)s([q,x])s(x)$ and
$u\psi_q(s(x))=u(s([q,x]))\,b_u(x)s(x)$. Because $[q,x]\in Q'$,
$s([q,x])$ centralizes $N\ni b_u(x)$. So the two agree iff
$u(s([q,x]))=s([q,x])$. As $s$ is a homomorphism and $Q'$ is generated
by the $[q,x]$:
$$u\in F^+:=C_{R(P)}(\{\psi_q\})\iff u\ \text{fixes } s(Q')\ \text{pointwise}.\tag{3}$$
Inside $T_Q(P)$, conjugation by $s^+(q)$ on $(1,u)$ gives
$(1,\psi_q u\psi_q^{-1})$. So $F^+=C_{N^+}(s^+(Q))$ with $N^+=R(P)$.

**$Z(N^+)\le Z(P^+)$.** This uses only $\alpha(Q')=1$. Put
$a_y=c_{s(y)}\psi_y^{-1}\in R(P)$. It acts as $\alpha_y$ on $N$, and it
fixes $s(Q)$ pointwise because $\psi_y^{-1}(s(x))=s(y^{-1}xy)$. Since
$\psi_q$ fixes $N$ and maps $s(Q)$ into $s(Q)$, one checks
$a_y\psi_q(ns(x))=\alpha_y(n)s(qxq^{-1})=\psi_q a_y(ns(x))$, so
$a_y\in F^+$.

Let $u\in Z(R(P))$. Then $u|_N$ commutes with every $\alpha_y=a_y|_N$.
Applying $u$ to $s(y)ns(y)^{-1}=\alpha_y(n)$ gives
$b_u(y)\alpha_y(u(n))b_u(y)^{-1}=\alpha_y(u(n))$. As $u(N)=N$, this
shows $b_u(y)\in Z(N)$. Next, $ua_x=a_xu$ evaluated at $s(y)$ gives
$\alpha_x(b_u(y))=b_u(y)$. By (4), $b_u$ is then a homomorphism into
the abelian group $Z(N)$, so it kills $Q'$. Hence $u$ fixes $s(Q')$
and $u\in F^+$ by (3). Since $P^+=N^+s^+(Q)$, this gives
$Z(N^+)\le Z(P^+)$; that is, $s^+(Q)$ acts trivially on $Z(N^+)$.

### 2. Propagation (A): the step replacing the class-two argument

Assume (H). Let $u\in R(P)$ and $z\in Q'$, $x\in Q$.

- **$b_u(z)\in Z(N)$.** Since $s(z)$ centralizes $N$, applying $u$ to
  $s(z)ns(z)^{-1}=n$ gives $b_u(z)u(n)b_u(z)^{-1}=u(n)$ for all $n$.
  As $u(N)=N$, $b_u(z)\in Z(N)$.
- **$b_u|_{Q'}$ is a homomorphism.** By (4), since $\alpha_z=1$ for
  $z\in Q'$.
- **$b_u|_{Q'}$ is $Q$-equivariant.** Apply $u$ to
  $s(xzx^{-1})=s(x)s(z)s(x)^{-1}$:
  $$u(s(xzx^{-1}))=b_u(x)\,\alpha_x(b_u(z))\,s(xzx^{-1})\,b_u(x)^{-1}
     =\alpha_x(b_u(z))\,s(xzx^{-1}).$$
  Here $s(xzx^{-1})$ commutes with $b_u(x)\in N$ because
  $xzx^{-1}\in Q'$, and $\alpha_x(b_u(z))\in Z(N)$ commutes with
  $b_u(x)$. Hence $b_u(xzx^{-1})=\alpha_x(b_u(z))$.

By (H), $\alpha_x$ is trivial on $Z(N)$, so $b_u(xzx^{-1})=b_u(z)$.
Thus $b_u([x,z])=b_u(xzx^{-1})b_u(z)^{-1}=1$. Since $\gamma_3(Q)$ is
generated by such $[x,z]$ and $b_u|_{Q'}$ is a homomorphism,
$b_u(\gamma_3 Q)=1$; that is, **every $u\in R(P)$ fixes
$s(\gamma_3Q)$ pointwise**.

Now let $\alpha^+_q=c_{\psi_q}|_{R(P)}$. For $z\in Q'$, the
computation proving (3) shows that $\psi_z$ commutes with $u$ iff $u$
fixes $s([z,x])$ for all $x$. Since $[z,x]\in\gamma_3(Q)$, this holds
for every $u$. Hence $\alpha^+(Q')=1$. Together with
$Z(N^+)\le Z(P^+)$ from §1, the successor has (H) via $s^+$. By
induction, (H) holds at every later level with the iterated twisted
sections.

### 3. Local inequality (B) for arbitrary $Q$

For $h=g^{\pm1}$ put $t_h(x)=h(s(x))s(x)^{-1}\in N$. Suppose all
$t_h(x)\in F$. Write $g(s(x))=ts(x)$ with $t\in F$. Since $t$
centralizes $s(Q)$,
$$[ts(x),s(y)]=t\,s(x)s(y)s(x)^{-1}s(y)^{-1}t^{-1}=t\,s([x,y])\,t^{-1}=s([x,y]).$$
Similarly $[s(x),g^{-1}(s(y))]=[s(x),t's(y)]=t's([x,y])t'^{-1}=s([x,y])$
with $t'\in F$. Applying $g$ to the second identity gives
$g(s([x,y]))=[g(s(x)),s(y)]=s([x,y])$. So $g$ fixes $s(Q')$, which is
a contradiction. Hence an active $t\notin F$ exists. **No centrality
of $s(Q')$ is used.**

The rest is class-free:

- $r_B(h)$ is the index of $B\cap\{b:h(b)\in bC\}$ in $B$, hence
  $r_B(g)=r_B(g^{-1})$.
- **Strictness.** If $r_J(g)=r_N(g)$, then for every $a\in F$ there is
  $j\in J$ with $k=j^{-1}a\in F$ and $h(k)=kc$, $c\in C$. Since $s(x)$
  commutes with $k$, $ts(x)=h(s(x))$ commutes with $kc$, hence with
  $k$ ($c$ central). So $t$ commutes with $k\equiv a \bmod J$, giving
  $[t,F]\le J$. This contradicts (1) because $t\notin F$.
- **Bound.** $[t,j]=h([s(x),h^{-1}(j)])=h([s(x),h^{-1}(j)j^{-1}])$
  because $s(x)$ centralizes $J\le F$. This depends only on
  $h^{-1}(j)j^{-1}C$, since $C\le Z(P)$. So it takes at most
  $r_J(g)$ values.

### 4. Output condition (1) under (H) (any $Q$)

Assume (H) at $P$. Let $J^+=\{c_n:n\in N\}\trianglelefteq R(P)$. Then
$J^+\le F^+$, since $\psi_q$ fixes $N$, so
$\psi_qc_n\psi_q^{-1}=c_{\psi_q(n)}=c_n$.

Let $u\in R(P)$ with $[u,F^+]\le J^+$. Then:
- $[u,c_{s(y)}]=c_{u(s(y))}c_{s(y)}^{-1}=c_{b_u(y)}\in J^+$.
- $[u,a_y]\in J^+$, because $a_y\in F^+$.

The elements $u,a_y,c_{s(y)},\psi_y$ all preserve $N$, so they
normalize $J^+$. Modulo $J^+$, $u$ commutes with $a_y$ and $c_{s(y)}$,
hence with $\psi_y=a_y^{-1}c_{s(y)}$; so $[u,\psi_y]\in J^+$. But
$[u,\psi_y]$ is trivial on $N$, and $c_n$ trivial on $N$ forces
$n\in Z(N)\le Z(P)$, so $c_n=1$. Hence $[u,\psi_y]=1$ for all $y$, and
$u\in F^+$. So (1) holds at $P^+$ with $J=J^+$, $F=F^+$. Also
$J^+\trianglelefteq N^+$, and $C^+=Z(N^+)\le Z(P^+)$ by §1.

### 5. Descent (C)

**Direct propagates (any $Q$).** If $s(Q)$ centralizes $N$, then
$\psi_q=c_{s(q)}$. For $u\in R(P)$, the first bullet of §2 (valid for
all $z$, since now $\alpha=1$) gives $b_u(Q)\le Z(N)\le Z(P)$. Then
$u\psi_qu^{-1}=c_{u(s(q))}=c_{b_u(q)s(q)}=\psi_q$, so $s^+(Q)$
centralizes $N^+$ and the successor is direct. By periodicity (each
level is isomorphic over $Q$ to a later level), if any level is direct
then every level is. An isomorphism over $Q$ induces an isomorphism of
successors over $Q$ by conjugating the $\operatorname{Aut}$
coordinate.

**Descent.** So suppose every level is nondirect, and $P_k$ has (H).
By §2, every $P_i$ with $i\ge k$ has (H) via iterated twisted sections
$s_i$. Let $F_i=C_{N_i}(s_i(Q))$, $C_i=Z(N_i)\le Z(P_i)$, and for
$i\ge k+1$ let $J_i=\{c_n:n\in N_{i-1}\}$. By §4, (1) holds at every
$i\ge k+1$.

Nondirectness gives $F_i\ne N_i$: otherwise $N_i\times s_i(Q)=P_i$
over $Q$. The converse is false. Failure of this particular section
to centralize $N_i$ does not prove the cover is nondirect; another
section may centralize $N_i$. The descent uses only the forward
implication, applied to the chosen twisted sections.

Put
$$b_i=\min_{u\in N_i\setminus F_i}|\{[u,j]:j\in J_i\}|\qquad(i\ge k+1).$$

Take $g\in N_{i+1}\setminus F_{i+1}=R(P_i)\setminus F_{i}^+$. By (3),
$g$ moves $s_i(Q')$. We have $[g,c_n]=c_{g(n)n^{-1}}$, and
$c_m=c_{m'}$ iff $m^{-1}m'\in N_i\cap Z(P_i)=C_i$ (here
$N_i\cap Z(P_i)\le Z(N_i)=C_i\le Z(P_i)$). Hence
$|\{[g,j]:j\in J_{i+1}\}|=r_{N_i}(g)$.

Applying (B) at level $i$ gives $t\in N_i\setminus F_i$ with
$b_i\le|\{[t,j]:j\in J_i\}|\le r_{J_i}(g)<r_{N_i}(g)$. Minimizing
over $g$:
$$b_i<b_{i+1}\qquad(i\ge k+1).$$

But $1\le b_i\le|N_i|$, and $|N_i|$ takes at most $L$ values by
periodicity. This is a contradiction. No return of the sections with
the period is needed. ∎

### 6. Class-two recovery, and the remaining gap

**Class-two recovery.** Assume $Q'\le Z(Q)$. Let
$Y=T_Q(P)$. For $q\in Q$ define $\varphi_q:Y\to Y$ by
$\varphi_q(v,b)=(qvq^{-1},b)$. This preserves $Y$: $[q,v]\in Z(Q)$, so
$qvq^{-1}$ and $v$ induce the same inner automorphism, and the
automorphism coordinate of $(v,b)$ still matches. Thus
$s_2:q\mapsto(q,\varphi_q)$ is a homomorphic section of the second
successor $T_Q(Y)$. If $z\in Z(Q)$, then $\varphi_z=\mathrm{id}$, and
conjugation in the subgroup $T_Q(Y)\le Q\times\operatorname{Aut} Y$
by $(z,\mathrm{id})$ is trivial. So $s_2(Z(Q))$ is central in
$T_Q(Y)$. In particular this section kills $Q'$.

Section 1, which needs only $\alpha(Q')=1$, supplies a twisted section
of the third successor with $Z(N^+)\le Z(P^+)$. For $z\in Q'$,
criterion (3) says that twisted generator commutes with every relative
automorphism if and only if those automorphisms fix the image of
$[z,Q]$. That commutator subgroup is $\gamma_3(Q)=1$, so the twisted
section kills $Q'$. The third successor therefore has (H). Part (C)
forces every periodic orbit over such a $Q$ to be direct.

**Weaker sufficient trigger.** Section 2 shows the following. Suppose a
level has a section with $\alpha(Q')=1$ and every $Q$-equivariant
homomorphism $\beta:Q'\to Z(N)$ (with $Q$ acting by conjugation on
$Q'$ and by $\alpha$ on $Z(N)$) kills $\gamma_3(Q)$, meaning
$\beta(\gamma_3(Q))=1$. Then the **next** level has (H): every
$b_u|_{Q'}$ is such a $\beta$, so $R(P)$ fixes $s(\gamma_3Q)$, and §1
needs only $\alpha(Q')=1$. This holds if $\gamma_3(Q)=1$, and also if
no $Q$-equivariant homomorphism $Q'\to Z(N)$ is nontrivial on
$\gamma_3(Q)$.

The centre hypothesis cannot simply be dropped from the pointwise-fixing
argument. Check 1 contains a cover whose tested action kills $Q'$ but
is nontrivial on $Z(N)$, and for that section $R(P)$ moves
$s(\gamma_3Q)$ (`nonH_gamma3moved`). "Non-H" here means that the tested
section fails (H). It is not an exhaustive search over other sections.
The observed movement refutes dropping the centre condition in the
argument of §2; it does not by itself prove that no section of that
cover has (H).

**Open gap.** It remains to decide whether every NDL over a base of
class $\ge3$ eventually admits an (H)-level, or even a section with
$\alpha(Q')=1$. "Once split, always split" does hold:
$q\mapsto(q,c_{s(q)})$ is a section of the successor. However, its
action need not kill $Q'$, and the class-two re-sectioning only gives
a partial section over $Z_2(Q)$. No proof of an initial (H)-level for
a general base is claimed.

The draft's optional elementary-rank sketch is omitted. It is not used
in (A)–(C).

## Computational checks (GAP 4.16.1)

All scripts load `screenlib.g` and print `SELFTEST OK`. In GAP the
twisted map is implemented as $s(y)\mapsto s(y^q)=s(q^{-1}yq)$, i.e.
$\psi_{q^{-1}}$; this generates the same group of maps. Counts below
are read from the saved logs, not from the draft's intermediate
prefix.

**`Lnd3a_check1.g` → `Lnd3a_check1.out`.** Bases: $Q=D_{16}$,
$SD_{16}$, $Q_{16}$ (class 3) and the first three class-$\ge3$ groups
of order 32, namely SmallGroup(32,6), (32,7) and (32,8). Kernels:
$N\in\{D_8,Q_8,C_2^2,C_4\times C_2\}$. The script enumerates all
nontrivial action classes $Q\to\operatorname{Aut}N$ killing $Q'$ and
forms $P=N\rtimes Q$; $R(P)$ is computed from `AutomorphismGroup(P)`.
Tests: every $\psi_q$ is an automorphism; (3); under (H), every
$u\in R$ fixes $s(\gamma_3Q)$; $Z(R)\le F^+$; output condition (1);
and the local inequality (2) on the input whenever a normal $J\le F$
satisfies (1).

The saved log completes the 2-primary census and then continues into
the order-81 census before stopping, with no `ALL DONE` line. The
completed 2-primary record is

```
p=2 DONE rec( ZRinFplusOK := 276, crit3ok := 276, gamma3fixedOK := 162,
  localCovers := 66, noJ := 210, nonH_gamma3fixed := 113,
  nonH_gamma3moved := 1, out1OK := 162, outputFequalsN := 162 )
```

So 276 covers, 162 with (H) for the tested section, and 0 failures.
Every such (H)-cover has $F^+=R(P)$: the twisted section centralizes
the successor kernel, so the successor is direct via that section.
The single `nonH_gamma3moved` is the negative control of §6, at
$Q=$ SmallGroup(32,6) with $N=$ SmallGroup(8,2). It is a failure of
(H) for the tested action, not a search over all sections. The draft's
citation of a 210-case prefix was a valid intermediate snapshot; it is
not the completed 2-primary count. The log then reaches cumulative
386 during $Q=$ SmallGroup(81,8), $N=$ SmallGroup(27,3), and stops.
That incomplete odd-order prefix shows the same two $F^+\ne R$
shortfalls identified by check 5; it is not a second census.

**`Lnd3a_check4.g`.** This repeats the tail of the completed
2-primary census: the remaining kernel for (32,7), and (32,8) with
all four kernels. Its 66 covers and 29 (H)-covers are already inside
the 276. It is not added again. No `*FAIL` counter was created.

**`Lnd3a_check5.g` → `Lnd3a_check5.out`.** Two class-3 bases of order
81, SmallGroup(81,7) and (81,8), with
$N\in\{3^{1+2}_+,3^{1+2}_-,C_3^2\}$. Final record, with no `*FAIL`
counter:

```
CHECK5 DONE rec( ZRinFplusOK := 170, crit3ok := 170, gamma3fixedOK := 162,
  nonH_gamma3fixed := 8, out1OK := 162, outputFequalsN := 160 )
```

Thus 170 covers, 162 with (H) for the tested section, and exactly two
(H)-covers with $F^+\ne R(P)$. Both are the unique action, among the
25 nontrivial actions killing $Q'$, whose image is the full inner
automorphism group of $N=$ SmallGroup(27,3): one over (81,7) and one
over (81,8). For each, (3), $\gamma_3$-fixing, $Z(R)\le F^+$ and the
output condition (1) hold, and (1) is nontrivial because $F^+$ is
proper. These are **not** nondirect outputs. The implication used in
§5 is that nondirectness forces the chosen section to satisfy
$F\ne N$, not the converse.

**Revision recheck, `Lnd3a_rev_recheck.g` → `Lnd3a_rev_recheck.out`**
(GAP 4.16.1, this revision). For each of those two full-inner covers
the author's `TestCover` reports `crit3ok`, `gamma3fixedOK`,
`ZRinFplusOK` and `out1OK`, and does not set `outputFequalsN`. An
independent search in $C_P(N)$ finds a homomorphic section of image
order 81, intersection with $N$ of order 1, commutator with $N$ of
order 1, and product of order 2187. So both inputs are direct over
$Q$. Stabilizing the kernel and the fibres of that section gives
$|R(P)|=3888$, and conjugation by the section centralizes $R(P)$. So
both successors are direct as well. The same run reproduces the
negative control: among the 17 actions of SmallGroup(32,6) on
SmallGroup(8,2) killing $Q'$, exactly one moves $s(\gamma_3Q)$.
Output ends with `REV RECHECK DONE`.

Non-overlapping totals, using the completed 2-primary record plus
check 5, are 446 covers and 324 with (H) for the tested section.
There were 0 failures of (3), of $Z(R)\le F^+$, of (A)'s
$\gamma_3$-fixing, or of output (1). For 322 of these 324 (H)-covers,
$F^+=R(P)$, so the successor is direct via the twisted section. The
log never records `inputDirect`, so that tested section does not
centralize $N$; directness of those inputs by some other section was
not checked. The remaining two are the order-81 covers above: the
twisted section does not centralize the successor kernel, but both
the input and the successor are direct via another section. None of
these runs produces a nondirect (H)-output. They do not prove that
every (H)-cover is direct.

**`Lnd3a_check2.g` → `Lnd3a_check2.out`** (positive mover control,
class 3 and 4).
- Setup: $N=D_8^4$, acted on through $Q^{ab}=C_2^2$ by the shear
  matrices of Lnp2, over $Q=D_{16},SD_{16},Q_{16}$ (class 3) and
  (32,18), (32,19), (32,20) (class 4). The script builds an explicit
  $g\in R(P)$ that cycles the factors and multiplies the section
  generators by diagonal elements.
- Output for every base: `H_ZNcentral=true`, `alphaKillsQder=true`,
  `overQ=true`, `movesDer=true`, `cond1J1=true`, `ineq2_J1=true`.
- Numbers for $|Q|=16$: active $t\notin F$ count $24$, $r_J=1<r_N=64$,
  $|F|=256$, $|P|=65536$. For $|Q|=32$: active count $48$, same
  $r$-values, $|P|=131072$.
- Conclusion: (B) holds with genuine movers over class $\ge3$ bases.

**`Lnd3a_check3.g` → `Lnd3a_check3.out`.** Check 2 plus
twisted-section tests on the same six covers. On every base:
`psiAut=true`, `gFixesGamma3=true`, `crit3perGen=true`,
`gCommutesAllPsi=false`, and `innerCommutePsi=true`.

**Screen and further controls.** The revision rerun of
`Lnd3a_s1_screen.g` printed `SCREEN PASS`
(`Lnd3a_rev_screen.out`). The mutant `Lnd3a_s1_mutant.g` printed
`SCREEN FAIL B: commutator bound |[t,J]|=3 r_J=3 r_N=18`
(`Lnd3a_rev_mutant.out`). An independent class-free stress test of
(B), with $Q=D_{10}$ not killing $Q'$, is in `Lnd3a_ver1_local.out`:
348 inequalities passed, including 60 nontrivial equalities on the
left and eight pairs with $g(J)\ne J$.

## Relevance

Lnp2 closed the nondirect leaf only for class-two bases. Lnd3a shows
that the descent (the local inequality, the twisted sections,
criterion (3), output condition (1), and the increasing invariant
$b_i$) works over every finite base. The new ingredient is
equivariance of the relative cocycle on $Q'$: under (H) it kills
$\gamma_3$, so (H) is self-propagating. The gap for class $\ge3$ is
thereby reduced to one sharper statement, which is not proved here:

> *every periodic orbit of nondirect covers over $Q$ contains a level
> with a homomorphic section whose action kills $Q'$ and fixes $Z(N)$.*

By the weaker trigger in §6, it even suffices to find a level with
$\alpha(Q')=1$ such that every $Q$-equivariant homomorphism
$Q'\to Z(N)$ kills $\gamma_3(Q)$. The two order-81 covers in which the
twisted section fails to centralize the successor kernel do not bear
on this gap: both are direct. The remaining work is the "first
section" step, not the descent.

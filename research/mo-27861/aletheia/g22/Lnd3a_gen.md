# Lnd3a: no NDL over any finite base once one level has a "derived-trivial, centre-trivial" section

Role: GENERATOR (obstruct). Task: extend Lnp2 (no NDL over class-two
bases) to all finite bases $Q$. **Status: partial.** Every step of
Lnp2 except one works for arbitrary finite $Q$. The exception is
Lnp2 §2's construction of a first section whose action kills $Q'$,
which uses $Q'\le Z(Q)$. Below, that construction is replaced by an
explicit hypothesis (H). I prove that (H) propagates along $T_Q$ for
**every** finite $Q$. So a single (H)-level anywhere in a periodic
orbit forces the whole orbit to be direct. What remains open is the
existence of an (H)-level in an NDL over a base of class $\ge3$.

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
**no** level with property (H). Because (H) for class-two $Q$ holds
automatically from the third level on (Lnp2 §2), this recovers Lnp2.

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

**$Z(N^+)\le Z(P^+)$.** This is the argument of Lnp2 §2; it uses only
$\alpha(Q')=1$. Put $a_y=c_{s(y)}\psi_y^{-1}\in R(P)$. It acts as
$\alpha_y$ on $N$, and it fixes $s(Q)$ pointwise because
$\psi_y^{-1}(s(x))=s(y^{-1}xy)$. Since $\psi_q$ fixes $N$ and maps
$s(Q)$ into $s(Q)$, one checks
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

### 2. Propagation (A): the new step replacing Lnp2's class-two argument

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

This is Lnp2 §1. The only place where Lnp2 used $s(Q')\le Z(P)$ is
replaced as follows.

For $h=g^{\pm1}$ put $t_h(x)=h(s(x))s(x)^{-1}\in N$. Suppose all
$t_h(x)\in F$. Write $g(s(x))=ts(x)$ with $t\in F$. Since $t$
centralizes $s(Q)$,
$$[ts(x),s(y)]=t\,s(x)s(y)s(x)^{-1}s(y)^{-1}t^{-1}=t\,s([x,y])\,t^{-1}=s([x,y]).$$
Similarly $[s(x),g^{-1}(s(y))]=[s(x),t's(y)]=t's([x,y])t'^{-1}=s([x,y])$
with $t'\in F$. Applying $g$ to the second identity gives
$g(s([x,y]))=[g(s(x)),s(y)]=s([x,y])$. So $g$ fixes $s(Q')$, which is
a contradiction. Hence an active $t\notin F$ exists. **No centrality
of $s(Q')$ is used.**

The rest of Lnp2 §1 is verbatim and class-free:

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

### 4. Output condition (1) under (H) (Lnp2 §2, unchanged, any $Q$)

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
over $Q$. Put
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

### 6. What this replaces in Lnp2, and the remaining gap

| Lnp2 step | Class-two input used | Here (any finite $Q$) |
|---|---|---|
| §1 active $t$ exists | $s(Q')\le Z(P)$ | not needed (§3) |
| §1 strictness/bound | none | verbatim |
| §2 first section with $\alpha(Q')=1$ | $(v,b)\mapsto(qvq^{-1},b)$ is an automorphism of $T_Q(P)$ only for $q\in Z_2(Q)$ | **hypothesis (H)** |
| §2 twisted section, (3), $Z(N^+)\le Z(P^+)$, (1) | $\alpha(Q')=1$ only | verbatim |
| §2 keeping $\alpha^+(Q')=1$ | trivially true (class two: $\gamma_3=1$) | **new: $b_u|_{Q'}$ is $Q$-equivariant into $Z(N)$, so it kills $\gamma_3$** |
| §3 descent | none | verbatim |

**Weaker sufficient trigger.** §2 shows the following. Suppose a level
has a section with $\alpha(Q')=1$ and every $Q$-equivariant
homomorphism $\beta:Q'\to Z(N)$ (with $Q$ acting by conjugation on
$Q'$ and by $\alpha$ on $Z(N)$) kills $\gamma_3(Q)$. Then the **next**
level has (H): every $b_u|_{Q'}$ is such a $\beta$, so $R(P)$ fixes
$s(\gamma_3Q)$, and §1 needs only $\alpha(Q')=1$. For example, this
holds if $\gamma_3(Q)=1$ (class two), or if $Q'$ has no nontrivial
quotient embedding $Q$-equivariantly into $Z(N)$ on which
$\gamma_3(Q)$ is nontrivial. Check 1 contains a cover with
$\alpha(Q')=1$ but $\alpha$ nontrivial on $Z(N)$ in which $R(P)$
**does** move $s(\gamma_3Q)$ (counter `nonH_gamma3moved`). So the
centre hypothesis in (H) cannot simply be dropped from the
propagation step.

**Open gap.** It remains to decide whether every NDL over a base of
class $\ge3$ eventually admits an (H)-level, or even a section with
$\alpha(Q')=1$. "Once split, always split" does hold: $q\mapsto(q,c_{s(q)})$
is a section of the successor. However, its action need not kill
$Q'$, and the Lnp2 re-sectioning only gives a partial section over
$Z_2(Q)$.

**Remark (elementary-rank route, conditional; from a sibling agent,
checked only as a sketch).** Let $V=\Omega_1Z(N)$ and let $a(\cdot)$
be the maximal elementary abelian $p$-rank. Take a maximal elementary
abelian $A\ge V$ in $N$. The group generated by $c_A$ and the cocycle
shifts $y\mapsto y\,z(\pi y)$ ($z\in Z^1(Q,V)$) is elementary abelian
in $R(P)$, and it meets $c_A$ exactly in the coboundaries. This gives
$a(R(P))\ge a(N)-\dim V^Q+\dim H^1(Q,V)$, which is strict when $Q$
acts trivially on $V$ and $d(Q)\ge2$. It fails for modules with
$H^1=0$, so it is not used in the claim.

## Computational checks (GAP 4.16.1, all actually run; scripts and outputs in this folder)

All scripts load `screenlib.g` and print `SELFTEST OK`. In GAP the
twisted map is implemented as $s(y)\mapsto s(y^q)=s(q^{-1}yq)$, i.e.
$\psi_{q^{-1}}$; this generates the same group of maps.

**`Lnd3a_check1.g` → `Lnd3a_check1.out`.** Bases: $Q=D_{16}$,
$SD_{16}$, $Q_{16}$ (class 3) and the first class-$\ge3$ groups of
order 32. Kernels: $N\in\{D_8,Q_8,C_2^2,C_4\times C_2\}$. The script
enumerates all nontrivial action classes $Q\to\operatorname{Aut}N$
killing $Q'$ and forms $P=N\rtimes Q$; $R(P)$ is computed from
`AutomorphismGroup(P)`. Tests:
- every $\psi_q$ is an automorphism (`psiFAIL` never occurs);
- (3): $C_R(\psi)$ equals the set of $u$ fixing $s(Q')$ (`crit3ok`);
- under (H), every $u\in R$ fixes $s(\gamma_3Q)$ (`gamma3fixedOK`);
- $Z(R)\le F^+$ (`ZRinFplusOK`);
- output condition (1) with $J^+=\operatorname{Inn}$-image of $N$
  (`out1OK`);
- local inequality (2) on the input for every normal $J\le F$
  satisfying (1).

The run hit its 900 s limit during $Q=$ SmallGroup(32,7),
$N=$ SmallGroup(8,2). Cumulative totals at that point:

```
ZRinFplusOK := 210, crit3ok := 210, gamma3fixedOK := 133, out1OK := 133,
outputFequalsN := 133, nonH_gamma3fixed := 76, nonH_gamma3moved := 1,
localCovers := 53, noJ := 157      (no *FAIL counter ever created)
```

That is: 210 covers over $D_{16},SD_{16},Q_{16}$, (32,6), (32,7); 133
with (H); zero failures. All small (H)-examples turn out direct at the
output, so this check exercises (A) and (4) but not (2) with movers.
The single `nonH_gamma3moved` is the negative control for the centre
hypothesis (§6).

**`Lnd3a_check4.g` / `Lnd3a_check5.g`.** These complete check 1 with
the same code: the remaining kernel for (32,7) and the third
class-$\ge3$ group of order 32 (check 4), and two class-3 bases of
order 81 with $N\in\{3^{1+2}_\pm,C_3^2\}$ (check 5). Results are
recorded below.

Final outputs (no `*FAIL` counter was ever created):

```
Lnd3a_check4.out  (Q=(32,7) N=(8,2); Q=(32,8) all four kernels)
CHECK4 DONE rec( ZRinFplusOK := 66, crit3ok := 66, gamma3fixedOK := 29,
  localCovers := 13, noJ := 53, nonH_gamma3fixed := 37, out1OK := 29,
  outputFequalsN := 29 )
Lnd3a_check5.out  (Q=(81,7),(81,8); N=(27,3),(27,4),(9,2))
CHECK5 DONE rec( ZRinFplusOK := 170, crit3ok := 170, gamma3fixedOK := 162,
  nonH_gamma3fixed := 8, out1OK := 162, outputFequalsN := 160 )
```

The p=3 run has 2 (H)-covers whose output is **nondirect**
($F^+\ne R(P)$). There, (3), $\gamma_3$-fixing, $Z(R)\le F^+$ and the
nontrivial output condition (1) are all confirmed. Altogether, over
the class-3 bases $D_{16}$, $SD_{16}$, $Q_{16}$, (32,6), (32,7),
(32,8), (81,7) and (81,8):
- 446 covers were tested, 324 of them with (H);
- there were 0 failures of (3), $Z(R)\le F^+$, (A)'s $\gamma_3$-fixing,
  and output (1).

**`Lnd3a_check2.g` → `Lnd3a_check2.out`** (positive mover control,
class 3 and 4).
- Setup: $N=D_8^4$, acted on through $Q^{ab}=C_2^2$ by Lnp2's shear
  matrices, over $Q=D_{16},SD_{16},Q_{16}$ (class 3) and (32,18),
  (32,19), (32,20) (class 4). The script builds an explicit
  $g\in R(P)$ that cycles the factors and multiplies the section
  generators by diagonal elements.
- Output for every base: `H_ZNcentral=true`, `alphaKillsQder=true`,
  `overQ=true`, `movesDer=true`, `cond1J1=true`, `ineq2_J1=true`.
- Numbers for $|Q|=16$: active $t\notin F$ count $24$, $r_J=1<r_N=64$,
  $|F|=256$, $|P|=65536$. For $|Q|=32$: active count $48$, same
  $r$-values, $|P|=131072$.
- Conclusion: (B) holds with genuine movers over class $\ge3$ bases.
  The local inequality is exercised nontrivially (an active $t$
  exists, $|\{[t,j]\}|\le r_J<r_N$).

**`Lnd3a_check3.g` → `Lnd3a_check3.out`.** This is check 2 plus
twisted-section tests on the same six covers. On every base:
- `psiAut=true`: $\psi_q$ are automorphisms;
- `gFixesGamma3=true`: the mover fixes $s(\gamma_3Q)$, as (A)
  predicts;
- `crit3perGen=true`: $g\psi_q=\psi_qg$ iff $g$ fixes $s([q,Q])$,
  per generator $q$;
- `gCommutesAllPsi=false`: consistent with (3), since $g$ moves
  $s(Q')$;
- `innerCommutePsi=true`: $J^+\le F^+$.

## Relevance

The L_nondirect leaf (no NDL) was closed only for class-two bases
(Lnp2). Lnd3a shows that the whole descent machinery (the local
inequality, the twisted sections, criterion (3), the output condition
(1) and the increasing invariant $b_i$) works over **every** finite
base. There is one new ingredient: equivariance of the relative
cocycle on $Q'$ kills $\gamma_3$, so (H) is self-propagating. The
L_nondirect gap for class $\ge3$ is thereby reduced to a single
sharper, checkable statement:

> *every periodic orbit of nondirect covers over $Q$ contains a level
> with a homomorphic section whose action kills $Q'$ and fixes $Z(N)$.*

By the weaker trigger in §6, it even suffices to find a level with
$\alpha(Q')=1$ such that every $Q$-equivariant homomorphism
$Q'\to Z(N)$ kills $\gamma_3(Q)$. The remaining work
is therefore concentrated in the "first section" step, not in the
descent.

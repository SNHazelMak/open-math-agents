# N1 — The cover recursion over a complete base, the lifting group, and rigidity of the centreless quotient

Notation as in g11/O5. For a finite periodic tower $G_{i+1}=\operatorname{Aut}G_i$ with non-nilpotent
members, $K=G_i/Z_\infty(G_i)$ is centreless and invariant, $Q=K/\gamma_\infty(K)$, and
$G_i=K\times_Q P_i$, where $\pi_i:P_i\to Q$ is a nilpotent cover with kernel $N_i\cong Z_\infty(G_i)$
(O5, §§1–2). For a surjection $\pi:P\to Q$ put

$$
T_Q(P)=\{(q,\beta)\in Q\times\operatorname{Aut}P:\ \pi\beta=c_q\pi\}\xrightarrow{(q,\beta)\mapsto q}Q,
\qquad
\Lambda(P)=\{\lambda\in\operatorname{Aut}Q:\ \exists\beta\in\operatorname{Aut}P,\ \pi\beta=\lambda\pi\}.
$$

Two covers $\pi:P\to Q$ and $\pi':P'\to Q$ are **isomorphic over $Q$** if $\pi'\theta=\pi$ for some
isomorphism $\theta:P\to P'$. The **twist** of $(P,\pi)$ by $\lambda\in\operatorname{Aut}Q$ is $(P,\lambda\pi)$.
A component at $p$ is **direct** if $P_p\cong Q_p\times N_p$ over $Q_p$ (O5 §4).

## Claim

**Theorem N1.**

**(a) Exact recursion for an arbitrary complete base.** Let $K$ be any complete group
(centreless, $\operatorname{Aut}K=\operatorname{Inn}K$), $\rho:K\to Q=K/\gamma_\infty(K)$, and
$\pi:P\to Q$ **any** nilpotent cover. Then

$$
\operatorname{Aut}(K\times_Q P)\ \cong\ K\times_Q T_Q(P).
$$

No cycle hypothesis and no nilpotence of $T_Q(P)$ are needed. Moreover, for nilpotent covers $P,P'$
we have $K\times_Q P\cong K\times_Q P'$ if and only if $P\cong P'$ over $Q$. Consequently the tower
of $K\times_Q P$, as long as its covers stay nilpotent, is $K\times_Q T_Q^{\,i}(P)$. The tower is
periodic and nonconstant iff the $T_Q$-orbit of $P$ is nilpotent, returns to $P$ up to
isomorphism over $Q$, and $T_Q(P)\not\cong P$ over $Q$. This condition does not involve $K$, and
$T_Q=\prod_pT_{Q_p}$ prime by prime.

**(b) Lifting monotonicity.** $\operatorname{Inn}Q\le\Lambda(P)\le\Lambda(T_Q(P))$, and
$\Lambda(P,\lambda\pi)=\lambda\Lambda(P,\pi)\lambda^{-1}$. Hence $|\Lambda(P_i)|$ is constant around a cycle.
Also $\Lambda=\prod_p\Lambda_p$, and $\Lambda_p=\operatorname{Aut}Q_p$ for every direct component.

**(c) Rigidity of $K$.** On every periodic tower with non-nilpotent members, the automorphisms
of $K$ whose induced automorphism of $Q$ lies in $\Lambda(P_i)$ are exactly the inner ones:
$$\{\alpha\in\operatorname{Aut}K:\bar\alpha\in\Lambda(P_i)\}=\operatorname{Inn}K .$$
Equivalently $\Lambda(P_i)\cap I_K=\operatorname{Inn}Q$, where $I_K$ is the image of $\operatorname{Aut}K\to\operatorname{Aut}Q$. In
particular $\operatorname{Out}K\to\operatorname{Out}Q$ is injective, and **$K$ is complete unless some component is
nondirect**. A nondirect component has $Q_p$ nonabelian and $|N_p|\ge p^{d(Q_p)+1}$, by O5 §4.

**(d) Transfer.** If any nonconstant periodic tower has centreless quotient with nilpotent residual
quotient $Q$, then for **every** complete $K'$ with $K'/\gamma_\infty(K')\cong Q$, the groups
$K'\times_Q P_i$ also form a nonconstant periodic tower. So the non-nilpotent case of MO 27861
is exactly the question of $p$-local $T_{Q_p}$-dynamics of nilpotent covers.

**(e) Computation, all centreless $K$ with $|K|\le120$.** Of the 90 nontrivial centreless groups of
order $\le120$, conditions (c) and O5 §4 eliminate 80. The only possible centreless quotients of a
nonconstant cycle are the following ten.

* The 8 complete groups $S_3$, $F_{20}$, $S_4$, $F_{42}$, $(54,6)$, $F_{110}$, $S_5$ and $(120,36)$. All
  have abelian $Q$, so by O5 every component is direct and $G_i=K\times H_i$.
* $(72,40)=(S_3\times S_3)\rtimes C_2$ with $Q=D_8$, and $(72,41)=C_3^2\rtimes Q_8$ with $Q=Q_8$. For
  both, $\operatorname{Aut}K\to\operatorname{Aut}Q$ is onto. So (c) forces $\Lambda(P_i)=\operatorname{Inn}Q$ (order 4):
  **no outer automorphism of $Q$ lifts to any $P_{i,2}$**.

For covers $P_2\to Q\in\{D_8,Q_8\}$ with $|P_2|=64$, the T-orbit filter leaves 121 covers
undecided. The $\Lambda$ condition then excludes all 27 $Q_8$-covers in the undecided classes and 44 of
the 115 $D_8$-covers there. In particular $A_5$, $A_4$, $D_{10}$, $S_3\times S_3$, $A_4\times S_3$ and
$C_3^2\rtimes C_8$ are **not** the centreless quotient of any cycle.

## Proof

Conventions: $c_q(y)=qyq^{-1}$. All groups are finite. Write $H(X)=Z_\infty(X)$ and
$D(X)=\gamma_\infty(X)$.

### (a)

Let $G=K\times_QP=\{(k,x):\rho(k)=\pi(x)\}$ and $N=\ker\pi$. Both projections $G\to K$ and $G\to P$
are onto, because $\rho$ and $\pi$ are.

*Hypercentre.* $(k,x)(1,n)(k,x)^{-1}=(1,xnx^{-1})$, so $G$ acts on $1\times N$ through its
surjection onto $P$. Since $P$ is nilpotent, the upper central series of $P$ intersected with $N$
gives a $G$-central series of $1\times N$. Hence $1\times N\le H(G)$. Conversely, the image of
$H(G)$ in $K$ is a hypercentral normal subgroup: images of central series under surjections are
central series. So it lies in $H(K)=1$, since $K$ is centreless. Thus $H(G)\le G\cap(1\times P)=1\times N$,
and $H(G)=1\times N$, giving $G/H(G)\cong K$ via the first projection.

*Residual.* $D(K)\times1\le G$, because $\rho(D(K))=1$. It is the kernel of $G\to P$, so
$G/(D(K)\times1)\cong P$ is nilpotent and $D(G)\le D(K)\times1$. The image of $D(G)$ in $K$ is $D(K)$
(lower central series pass to quotients). Hence $D(G)=D(K)\times1$ and $G/D(G)\cong P$ via the
second projection.

*Automorphisms.* Let $\varphi\in\operatorname{Aut}G$. Since $H(G)$ and $D(G)$ are characteristic,
$\varphi$ induces $\alpha\in\operatorname{Aut}K$ and $\beta\in\operatorname{Aut}P$, and
$\varphi(k,x)=(\alpha k,\beta x)$, because an element of $G$ is determined by its two projections.
$K$ is complete, so $\alpha=c_k$ for a unique $k\in K$. The condition $\rho(c_kk')=\pi(\beta x)$ whenever
$\rho(k')=\pi(x)$ reads $c_{\rho(k)}\pi=\pi\beta$, using surjectivity of $G\to P$. Conversely, every pair
$(k,\beta)$ with $\pi\beta=c_{\rho(k)}\pi$ defines an injective, hence bijective, endomorphism of $G$.
The correspondence is multiplicative. Hence

$$
\operatorname{Aut}G\cong\{(k,\beta):\pi\beta=c_{\rho(k)}\pi\}
=\{(k,(q,\beta))\in K\times T_Q(P):\rho(k)=q\}=K\times_QT_Q(P).
$$

The projection $T_Q(P)\to Q$ is onto, because $(\pi(x),c_x)\in T_Q(P)$ for every $x\in P$. So this is a fibre
product of the same kind. If $T_Q(P)$ is nilpotent, the argument applies again, which gives the
tower formula by induction.

*Isomorphism criterion.* If $\theta:P\to P'$ satisfies $\pi'\theta=\pi$, then $(k,x)\mapsto(k,\theta x)$ is
an isomorphism. Conversely, let $\varphi:K\times_QP\to K\times_QP'$ be an isomorphism. As above,
$\varphi(k,x)=(\alpha k,\theta x)$ with $\bar\alpha\pi=\pi'\theta$, where $\bar\alpha$ is the automorphism of $Q$ induced by $\alpha$. Since
$K$ is complete, $\alpha=c_{k_0}$ and $\bar\alpha=c_{q_0}$ with $q_0=\rho(k_0)=\pi(x_0)$. Then
$\theta'=\theta c_{x_0}^{-1}$ satisfies $\pi'\theta'=c_{q_0}\pi c_{x_0}^{-1}=\pi$.

The periodicity/nonconstancy statement follows: $G_i\cong G_j$ iff $T^i(P)\cong T^j(P)$ over $Q$.
Prime localisation holds because Sylow subgroups of nilpotent groups are characteristic, so
$\operatorname{Aut}P=\prod_p\operatorname{Aut}P_p$, and $c_q$ and $\pi$ split over primes. This is O5 §3, formula (1).

### (b)

For $x\in P$, $\beta=c_x$ gives $\lambda=c_{\pi x}$, so $\operatorname{Inn}Q\le\Lambda(P)$.

Let $\lambda\in\Lambda(P)$ with $\pi\tilde\beta=\lambda\pi$. Define
$\Phi(q,\beta)=(\lambda q,\tilde\beta\beta\tilde\beta^{-1})$. Then
$\pi\tilde\beta\beta\tilde\beta^{-1}=\lambda\pi\beta\tilde\beta^{-1}
=\lambda c_q\pi\tilde\beta^{-1}=\lambda c_q\lambda^{-1}\pi=c_{\lambda q}\pi$. So $\Phi$ is an
automorphism of $T_Q(P)$ (its inverse uses $\lambda^{-1}$ and $\tilde\beta^{-1}$), and it covers
$\lambda$. Hence $\lambda\in\Lambda(T_Q(P))$.

Twisting: $\pi\beta=\mu\pi$ iff $(\lambda\pi)\beta=(\lambda\mu\lambda^{-1})(\lambda\pi)$.

On a cycle, the iterate $P_{i+n}$ is a twist of $P_i$ by some $\lambda$ (see (d)). So
$|\Lambda(P_i)|\le|\Lambda(P_{i+1})|\le\dots\le|\Lambda(P_{i+n})|=|\Lambda(P_i)|$, with equality throughout.

Prime splitting follows as in (a). For a direct component $P_p=Q_p\times N_p$, the map
$\lambda\times\mathrm{id}$ lifts any $\lambda$.

### (c)

O5 §1 shows that every automorphism of $G_i$ acts on $K=G_i/H(G_i)$ as an inner automorphism.
Note that $H(G_i)$ corresponds to $1\times N_i$ by the hypercentre computation in (a), which used only
that $K$ is centreless.

Let $\alpha\in\operatorname{Aut}K$ with $\bar\alpha\in\Lambda(P_i)$, and choose $\beta$ with
$\pi_i\beta=\bar\alpha\pi_i$. Then $(k,x)\mapsto(\alpha k,\beta x)$ preserves
$G_i=K\times_QP_i$, since $\rho(\alpha k)=\bar\alpha\rho(k)=\bar\alpha\pi_i(x)=\pi_i(\beta x)$. It is
therefore an automorphism of $G_i$ inducing $\alpha$ on $K$. So $\alpha$ is inner.

Conversely, inner automorphisms of $K$ induce inner automorphisms of $Q$, and these lie in $\Lambda$ by (b).
This gives the displayed equality and $\Lambda\cap I_K=\operatorname{Inn}Q$.

Injectivity of $\operatorname{Out}K\to\operatorname{Out}Q$: if $\bar\alpha\in\operatorname{Inn}Q\le\Lambda$, then
$\alpha\in\operatorname{Inn}K$.

If every component is direct, then $\Lambda=\operatorname{Aut}Q$ by (b), and so $\operatorname{Aut}K=\operatorname{Inn}K$. This recovers O5 §6.

A nondirect component has nonabelian $Q_p$ and $C_p<N_p$, with
$\operatorname{rank}\Omega_1(C_p)\ge d(Q_p)$ (O5 §4).

### (d)

Let $G_i=K\times_QP_i$ be a nonconstant cycle of period $n$, with $K$ arbitrary. Formula (1) of O5 gives
$P_{i+1}\cong T_Q(P_i)$ over $Q$, up to the coordinate choice on $Q$. The isomorphism
$G_n\cong G_0$ induces some $\alpha\in\operatorname{Aut}K$ and $\theta:P_n\to P_0$ with
$\bar\alpha\pi_n=\pi_0\theta$. That is, $P_n$ is isomorphic over $Q$ to the twist $(P_0,\bar\alpha^{-1}\pi_0)$.

$T$ commutes with twists: $(q,\beta)\mapsto(\lambda^{-1}q,\beta)$ is an isomorphism
$T_Q(P,\lambda\pi)\to T_Q(P,\pi)$, and it carries the projection to $\lambda^{-1}\circ$ projection.
Therefore $T^{nm}(P_0)\cong P_0$ over $Q$, where $m$ is the order of $\bar\alpha$.

All $P_i$ are nilpotent (O5). If $T(P_0)\cong P_0$ over $Q$, then $G_1\cong G_0$, which is false.

Now apply (a) to any complete $K'$ with $K'/\gamma_\infty(K')\cong Q$. The groups $K'\times_QP_i$ form a
periodic tower of period dividing $nm$. It is nonconstant because $P_1\not\cong P_0$ over $Q$.

### (e)

This is an application of (c) to the census below. Every surviving $K$ either is complete or has a
nonabelian Sylow subgroup in $Q$. With $Q$ abelian, every component is direct (O5 §4), so $K$ must be
complete.

For the excluded examples:

* $A_5$: $Q=1$ and $\operatorname{Out}=C_2$.
* $D_{10}$: $Q=C_2$, but $\operatorname{Out}D_{10}=C_2$ maps trivially.
* $A_4$, $S_3\times S_3$, $A_4\times S_3$ and $C_3^2\rtimes C_8$: these are incomplete with
  injective $\operatorname{Out}K\to\operatorname{Out}Q$, but $Q$ is abelian, so every component is
  direct and $K$ would have to be complete.

$\square$

## Computational checks

GAP 4.16.1 scripts in this directory. Every script was run with a time limit (`timeout -s KILL`),
and its output was saved next to it; every output ends in `DONE`.

1. **`N1_check_K.g` → `N1_check_K.out`.** There are 90 nontrivial centreless groups of order at most 120.
   The Sylow types of $Q$ are:

   | Sylow type | Count |
   |---|---|
   | C2 | 53 |
   | C3 | 20 |
   | C4 | 11 |
   | C2² | 8 |
   | C5 | 3 |
   | C7 | 1 |
   | C8 | 1 |
   | C2³ | 1 |
   | D8 | 1 |
   | Q8 | 1 |

   Only $(72,40)$, with $Q_2=D_8$, and $(72,41)$, with $Q_2=Q_8$, have a nonabelian Sylow subgroup in $Q$.

2. **`N1_check_recursion.g` → `N1_check_recursion.out`.**
   * Part (a): for complete $K$ and every nilpotent cover $P\to Q$ of the listed orders,
     `IdGroup(AutomorphismGroup(K x_Q P))` equals `IdGroup(K x_Q T_Q(P))`. Here $T_Q(P)$ is built
     explicitly with its projection.

     | $K$ | Cover orders | Agree / tested |
     |---|---|---|
     | $S_3$ | 4, 8, 16 | 89/89 |
     | $S_4$ | 4, 8 | 21/21 |
     | $F_{20}$, $Q=C_4$ | 8, 16 | 22/22 |
     | $F_{42}$, $Q=C_6$ | 12, 24 | 21/21 |

     That is 153 of 153, with **no mismatch**.
   * Census over all 90 $K$:
     * 8 are complete: $(6,1)$, $(20,3)$, $(24,12)$, $(42,1)$, $(54,6)$, $(110,1)$, $(120,34)$, $(120,36)$.
     * 9 are incomplete with $\operatorname{Out}K\to\operatorname{Out}Q$ injective:
       $(12,3)$, $(36,10)$, $(54,5)$, $(56,11)$, $(72,39)$, $(72,44)$, $(108,17)$ (all with $Q$ abelian),
       plus $(72,40)$ and $(72,41)$.
     * 73 fail injectivity, among them $D_{10}$, $A_5$, $F_{21}$ and all dihedral groups.

     $(72,40)$ is not complete.
3. **`N1_check_lambda.g` → `N1_check_lambda.out`.**
   * $(72,40)$: $\operatorname{Out}K=C_2$, $Q=D_8$, and $I_K=\operatorname{Aut}Q$ has order 8.
   * $(72,41)$: $\operatorname{Out}K=S_3$, $Q=Q_8$, and $I_K=\operatorname{Aut}Q$ has order 24.

   Hence (c) forces $\Lambda(P_i)=\operatorname{Inn}Q$, of order 4.
4. **`N1_check_lib.g`, `N1_check_cover_lib.g`, `N1_check_cover64.g` → `N1_check_cover64.out`.**
   This is forward T-iteration of all 408 covers $P\to Q\in\{D_8,Q_8\}$ with $|P|=64$ in the 96
   groups passing the O5 centre prefilter. The cap is $|P|\le4096$ and the depth is 6. Necessary
   conditions are checked at every orbit member:
   * O5 (2): $\operatorname{rank}\Omega_1(Z(P)\cap N)\ge d(Q)$;
   * $Z(P)\twoheadrightarrow Z(Q)$;
   * $R$ is a 2-group (O5 §3).

   Fates: 209 *dead* ($R$ not a 2-group), 78 *node* (a necessary condition fails), and 121 *big*.
   Of the *big* covers, orders grow $64\to512..2048\to2^{18}..2^{28}$ within two steps. No orbit
   repeated, and forward iteration cannot decide the *big* ones.
5. **`N1_check_lambda64.g` → `N1_check_lambda64.out`.** $|\Lambda(P)|$ for all 142 covers in the 30
   (group, $Q$-type) classes containing the 121 undecided covers. All 27 $Q_8$-covers have
   $|\Lambda|=8>4$. Of the 115 $D_8$-covers, 71 have $|\Lambda|=4$ and 44 have $|\Lambda|=8$. By (c) and
   check 3, the covers with $|\Lambda|=8$ cannot occur with $K=(72,40)$ or $(72,41)$, the only $K\le120$
   with these $Q$. The others can occur only if $|\Lambda|=4$ at every level.

## Relevance

* Part (a) turns the noncyclic-centre case into a statement about covers alone. A non-nilpotent
  witness with complete $K$ exists iff some nilpotent cover of $Q=K/\gamma_\infty K$ has a
  nonconstant periodic $T_Q$-orbit (isomorphism over $Q$). The iteration is verified exactly on 153 examples.
* Parts (d) and (e) show that $K$ is irrelevant up to $Q$, and that $K$ is complete except in the
  nondirect/nonabelian-$Q_p$ case.
* In that exceptional case, part (c) gives a new invariant, the lifting group $\Lambda$, monotone
  under $T$. It must meet the image of $\operatorname{Aut}K$ only in $\operatorname{Inn}Q$.
* For $|K|\le120$, only ten centreless quotients survive. The two incomplete ones need covers of
  $D_8$/$Q_8$ to which no outer automorphism of $Q$ ever lifts. This already excludes all $Q_8$
  candidates of order 64.

The remaining open core is the $p$-local $T_{Q_p}$-dynamics for nonabelian $Q_p$. The forward
computations show that these orbits grow very fast. A monotone size invariant for nondirect covers
would close the non-nilpotent case.

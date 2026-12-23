# Lnd3b — Elementary subgroups whose centralizers project onto the base

## Claim

Let $\pi:P\twoheadrightarrow Q$ be a surjection of finite groups, $p$ a
prime, $N=\ker\pi$, $V=\{v\in N\cap Z(P):v^p=1\}$, and
$d=\dim_{\mathbf F_p}\operatorname{Hom}(Q,C_p)$. Write
$c_x(y)=xyx^{-1}$. The successor is

$$
 P^+=T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}(P):
       \pi f=c_q\pi\},\qquad \pi^+(q,f)=q .
$$

Define the **integer**
$$
 m_p(\pi)=\max\{|E|: E\le N\text{ elementary abelian of exponent dividing }p,
                         \ \pi(C_P(E))=Q\}.
$$
The trivial group is allowed, and $E$ need not be normal. Then

$$
 \boxed{\qquad |V|\,m_p(\pi^+)\ \ge\ |V|^d\,m_p(\pi).\qquad} \tag{1}
$$

In particular, in **any periodic orbit of finite covers**, if $d\ge2$,
then $p\nmid |Z(P)\cap\ker\pi|$ at every level. A return is an
isomorphism commuting with projection to $Q$; a return up to a base
automorphism suffices as well.

Thus over **every noncyclic finite $p$-group $Q$**, the only periodic
cover by a finite $p$-group is the identity up to isomorphism over $Q$.
This excludes all nondirect local orbits (NDLs), in every class, even
constant nondirect orbits. In fact the intermediate covers need not
be $p$-groups. By the verified global transfer this proves the
mathematical assertion of **`L_nondirect` without any other open leaf**.

## Proof

### 1. Where the class-two section fails

In [Lnp2 §2](../g21/Lnp2_gen.md), for a split cover with section $s$,
the proposed $\psi_q$ fixes $N$ and sends $s(x)$ to $s(qxq^{-1})$.
The semidirect product relation requires the conjugation actions of
$s(x)$ and $s(qxq^{-1})$ on $N$ to agree. This condition for all
$q,x$ is equivalent to $s(Q')$ centralizing $N$. Having only $s(Z(Q))$
central does not suffice.

Here is a failure with base $Q=D_{16}=\langle r,b\mid
r^8=b^2=1,\ brb=r^{-1}\rangle$. Take $N=C_2^3$ with basis $x,y,z$
and use right conjugation $u^a=a^{-1}ua$ for this example. Let
the section generators $r,b$ act by
$$
 (x^r,y^r,z^r)=(xy,yz,z),\qquad (x^b,y^b,z^b)=(xy,y,z).
$$
These maps are invertible: the first squares to $x\mapsto xz$ fixing
$y,z$, the second squares to the identity. The composite for $brb$
sends $(x,y,z)$ to $(xyz,yz,z)$, the inverse of the first. Thus they
define a split cover of order $128$ with $s(r^4)$ central. However
$x^b=xy$ and $x^{rbr^{-1}}=xyz$; $\psi_r$ would fix $x,y$ and send
$b$ to $rbr^{-1}$, contradicting the first relation.

The repair is to transport **a subgroup mapping onto $Q$**, not a
section, and to measure the elementary subgroups it centralizes.
There is no requirement for a lift of any base element to fix all of
$N$, or even for the extension to split.

### 2. One-step growth

Use the diagonal map and central shears of
[N1f (f)1–3](../g13/N1f_rev.md). The following formulas verify the
needed identities also for general finite groups. The homomorphism
$$
 \Delta:P\longrightarrow P^+,\qquad x\longmapsto(\pi x,c_x)
$$
has kernel $N\cap Z(P)$ and $\pi^+\Delta=\pi$, so $\pi^+$ is onto.
For $u:Q\to V$ a homomorphism put
$$
 \tau_u(x)=x\,u(\pi x),\qquad
 S=\{(1,\tau_u):u\in\operatorname{Hom}(Q,V)\}.
$$
The correction is central, so $\tau_u$ is multiplicative. It does
not change $\pi x$, so composition corresponds to pointwise
multiplication of homomorphisms, with inverse from $u^{-1}$. The map
$u\mapsto(1,\tau_u)$ is injective by surjectivity of $\pi$. Thus $S$
is elementary abelian in $\ker\pi^+$ with $|S|=|V|^d$: choosing a
basis of $V$ gives $\dim V$ independent coordinates in
$\operatorname{Hom}(Q,C_p)$. Moreover $S$ centralizes $\Delta(P)$,
because $\tau_u c_x\tau_u^{-1}=c_{\tau_u(x)}=c_x$.

Now take **any** admissible $E$ and put $H=C_P(E)$, so $\pi(H)=Q$.
The key improvement over using all the kernel inners is
$$
                       \Delta(E)\cap S=1.                       \tag{2}
$$
Indeed, if $\Delta(e)=(1,\tau_u)$ with $e\in E$, then $c_e$ fixes
$H$ pointwise. Hence $u(\pi h)=1$ for all $h\in H$, forcing $u=1$.
This avoids the possible shear overlap for $\Delta(N)$ in N1f (f)3.

Consequently $E^+=\Delta(E)S$ is an elementary abelian subgroup of
$\ker\pi^+$, the internal direct product of the two displayed factors.
It is centralized by $\Delta(H)$ since $[E,H]=1$ and every shear
centralizes the entire diagonal. Crucially $\pi^+(\Delta(H))=Q$,
so **$E^+$ is again admissible**. Also
$E\cap\ker\Delta=E\cap V$ because $E\le N$ has exponent dividing $p$.
We have proved the exact formula
$$
                |E^+|\,|E\cap V|=|E|\,|V|^d.                  \tag{3}
$$
Choosing $E$ of maximum order gives (1) since $|E\cap V|\le |V|$.
Equivalently, a maximum $E$ contains $V$, as $EV$ is still admissible.
Neither the transport of $H$ nor the next application of (3) requires
$H$ to be a complement to $N$.

### 3. Periodicity

The integer $m_p$ depends only on the cover up to isomorphism, even
if the base is relabelled by an automorphism: such an isomorphism
preserves the kernel, elementary subgroups, their centralizers and
surjectivity on the centralizers. For $d\ge2$, (1) makes $m_p$
nondecreasing at **every** edge and strictly increasing at any edge
with $V\ne1$. Periodicity forbids even one such edge. By Cauchy's
theorem this says $p\nmid |N\cap Z(P)|$.

For a noncyclic finite $p$-group $Q$, $d\ge2$: the quotient
$Q/(Q^p Q')$ is elementary abelian and its dual is
$\operatorname{Hom}(Q,C_p)$. If cyclic, a single lift generates $Q$
by the Burnside basis theorem (equivalently every maximal subgroup of
a finite $p$-group has index $p$ and contains $Q^p Q'$). If $P$ is
a $p$-group and $N\ne1$, conjugation by $P$ on $N$ has non-singleton
orbits divisible in size by $p$, so $|N\cap Z(P)|\equiv |N|\equiv0$
modulo $p$, impossible. A surjection with trivial kernel is isomorphic
over $Q$ to the identity; its successor is the graph of conjugation
and is again isomorphic to the identity. This proves the local claim,
including the case of nonabelian $Q$ in [U2 (C)](../g19/U2_gen.md).

### 4. Global consequence

Apply the verified [S1 §1, (2)–(4)](../g15/S1_gen.md) and
[N1f (a4),(b)–(d)](../g13/N1f_rev.md) to any nonconstant finite
automorphism cycle with a non-nilpotent member $G$. They supply a
centreless $K=G/Z_\infty(G)$, its largest nilpotent quotient
$Q=K/\gamma_\infty(K)$, and nilpotent covers $\pi_i:P_i\to Q$
which return over $Q$ after possibly repeating the period to remove
a base twist. Here $P_{i+1}\cong T_Q(P_i)$ over $Q$ and
$G_i\cong K\times_Q P_i$. These inputs do **not** assume completeness
of $K$, nor that any particular local factor varies.

Apply (1) to these **whole** covers. For each prime with noncyclic
Sylow subgroup $Q_p$, we have $d_p(Q)=d_p(Q_p)\ge2$ by the direct
Sylow product of a finite nilpotent group. If $N_{i,p}$, the Sylow
$p$-subgroup of $\ker\pi_i$, were nontrivial, its intersection with
$Z(P_{i,p})$ would be nontrivial by the class equation just used.
This intersection lies in $Z(P_i)$ since other Sylow factors commute.
Thus $N_{i,p}=1$ at every such prime. The corresponding cover of
$Q_p$ is the identity up to isomorphism.

For the remaining $p$, $Q_p$ is cyclic (possibly trivial). Its local
successor is literally $Q_p\times R(P_{i,p})$ with first projection,
where $R$ means the automorphisms preserving the projection, since all
$c_q$ on $Q_p$ are trivial. By the product formula N1f (a4) the whole
successor is direct over $Q$. Hence by return every $\pi_i$ is direct,
so every automorphism of $Q$ lifts along it by acting on the first
factor. N1f (c), $r_K^{-1}(\Lambda(P_i))=\operatorname{Inn}K$ for the
induced map $r_K:\operatorname{Aut}K\to\operatorname{Aut}Q$ and the
liftable subgroup $\Lambda(P_i)$, now gives
$\operatorname{Aut}K=\operatorname{Inn}K$. Therefore $K$ is complete
and $G_i\cong K\times\ker\pi_i$ with nilpotent second factor. This
contradicts the last hypothesis of `L_nondirect`.

### Lean-facing statements

Use `Succ π ≤ Q × MulAut P` with membership
`∀ x, π (a.2 x) = a.1 * π x * a.1⁻¹` and `succProj π` its first
projection. A statement interface, not a checked Lean file:

```lean
def Admissible {P Q : Type} [Group P] [Group Q] (p : ℕ)
    (π : P →* Q) (E : Subgroup P) : Prop :=
  E ≤ π.ker ∧ (∀ x y : E, Commute x y) ∧ (∀ x : E, x ^ p = 1) ∧
    (Subgroup.centralizer (E : Set P)).map π = ⊤

-- Local strict form; Cp abbreviates Multiplicative (ZMod p).
theorem step {P Q : Type} [Group P] [Group Q] [Finite P] [Finite Q]
    {p : ℕ} (hp : p.Prime) (π : P →* Q) (hπ : Function.Surjective π)
    (two : Q →* Multiplicative (ZMod p) × Multiplicative (ZMod p))
    (htwo : Function.Surjective two)
    (hv : ∃ v : P, v ∈ π.ker ⊓ Subgroup.center P ∧ v ≠ 1 ∧ v ^ p = 1)
    (E : Subgroup P) (hE : Admissible p π E) :
    ∃ B : Subgroup (Succ π), Admissible p (succProj π) B ∧
      Nat.card E < Nat.card B

-- The global consequence in the namespace MO27861Skel:
theorem L_nondirect (G : Type) [Group G] (hG : OnCycle G)
    (hnil : ¬ Group.IsNilpotent G)
    (hnd : ∀ (K N : Type) [Group K] [Group N], ¬ DirectShape G K N) : False
```

For `step`, avoid dimension calculations: use just the $|V|^2$ shifts
factoring through `two` by assigning its two standard generators
arbitrarily in $V$. Use `MulAut.conj` in $\Delta$. The product map
$E\times V\times V\to E^+$ has kernel $(E\cap V)\times1\times1$ by
(2). `Nat.card` and the first isomorphism theorem suffice. This is
strict even without maximizing; for a period, start at a maximum at
the returning level and propagate admissible groups forward.

## Computational checks

[GAP 4.16.1 script](Lnd3b_check1.g) and [actual output](Lnd3b_check1.out);
run from `g22` inside the GAP runtime shell with
`timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g Lnd3b_check1.g < /dev/null`.
The script begins with `ScreenSelfTest()` and uses `U2Data` from
[U2_lib.g](../g19/U2_lib.g) for the action of the kernel stabilizer
in `AutomorphismGroup(P)`. It builds the full successor from the
preimage of $\operatorname{Inn}Q$ and the central lifts of $Z(Q)$:
choose one compatible $q$ per automorphism generator, then adjoin
the kernel of projection onto that automorphism coordinate. GAP uses
right actions, so its $(q,a)$ represents mathematical $(q,a^{-1})$.
The script separately constructs $\Delta$ and the individual basis
shears by generator images.

Across **30 edges** the script enumerated all kernel subgroups and
tested **94 admissible $E$**. It checked the diagonal kernel,
projection, shear order and commutation, (2), (3), and admissibility
including centralization by $\Delta(C_P(E))$. For **29 edges** it
also enumerated all subgroups of the target kernel to compute
$m_p(\pi^+)$ independently. Only the order-$8192$ target kernel was
omitted from that extra enumeration.

| Cover | $m_p(\pi)$ | Bound from (1) | $m_p(\pi^+)$ |
|---|---:|---:|---:|
| Failed $\psi_r$ example above | 2 | 4 | 8 |
| Its actual successor, order 512 | 8 | 32 | at least 32, by explicit subgroups |
| $D_{32}\to D_{16}$ by the centre | 2 | 4 | 4 |
| $D_{16}\times D_8\to D_{16}$ | 4 | 8 | 16 |
| $D_{16}\times C_2^2\to D_{16}$ | 4 | 16 | 16 |
| Cyclic twists at 2, $d=2$ | 2 | 4 | 8 |
| Cyclic twists at 2, $d=3$ | 2 | 8 | 16 |
| Cyclic twists at 3 | 3 | 9 | 27 |

The 25 cyclic twists take one action for each SmallGroups base of
order $16,32,81$ and class at least three: the first minimal generator
acts on $C_{p^2}$ by powering by $1+p$, the others trivially. The
failed-section control also checks by generator relations that
$\psi_r$ is not a homomorphism. On its next edge there are two
admissible groups of order eight; each has diagonal image of order two
and transports to a group of order 32. The run ended with
`Lnd3b CHECK1 PASS`. These computations are checks, not premises.

## Relevance

The coordinator suggested adjoining central shifts to kernel inners to
track elementary rank. The new constraint on the centralizer eliminates
their intersection and reproduces itself without a chosen splitting.
It turns the two-step shear bound into an indefinitely iterable strict
inequality. No upper bound on orders, period, or nilpotency class is
needed. This removes the nondirect case; the argument does not decide
the ordinary or cyclic-twist cases of MathOverflow 27861.

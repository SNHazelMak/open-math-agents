# Lnd4b — Relative hypercentral splitting and the small-character primes

## Claim

Let $\pi:P\twoheadrightarrow Q$ be a surjection of **arbitrary finite
groups**, $N=\ker\pi$, $c_x(y)=xyx^{-1}$, and
$$
 P^+=T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}P:\pi f=c_q\pi\},
 \qquad \pi^+(q,f)=q.
$$
Use $+$ on subgroups to mean the corresponding subgroup of the new
cover. Write $Z_\infty$ for the hypercentre, $\gamma_\infty$ for the
nilpotent residual, and put
$$
 H=N\cap Z_\infty(P),\quad L=\gamma_\infty(P),\quad
 D=P/H,\quad M=N/H,\quad C=N\cap Z(P).
$$
Let $d_p(X)=\dim_{\mathbf F_p}\operatorname{Hom}(X,C_p)$. Periodic
means that after a positive number of steps the cover returns up to
isomorphism over $Q$; fixed points are included.

**Relative splitting theorem.** On every edge the integer
$v_p(|M|)$ is nondecreasing for every prime $p$. More precisely,
with $\Delta(x)=(\pi x,c_x)$ and $W=\Delta^{-1}(H^+)$ one has
$$
 W\le H,\qquad
 |M^+|=|M|\, [H:W]\,[N^+:\Delta(N)H^+].                    \tag{1}
$$
Thus a $p$-factor in either index is a strictness witness. On a
periodic orbit the following conclusions hold simultaneously:

1. There is a **fixed cover** $\rho:D\twoheadrightarrow Q$, with kernel
   $M$, such that $M\cap Z(D)=1$ and
   $\{f\in\operatorname{Aut}D:\rho f=\rho\}=\{c_m:m\in M\}$.
   At every level
   $$
    P_i\cong D\times H_i,\qquad \pi_i(d,h)=\rho(d),\qquad
    N_i\cong M\times H_i,\qquad H_i=N_i\cap Z_\infty(P_i).
                                                               \tag{2}
   $$
   In particular $T_Q(D)\cong D$ over $Q$. Any nondirectness belongs
   entirely to this fixed cover, not to the varying factors.
2. Each $H_i$ is nilpotent. For each prime, with $H_{i,p}$ its Sylow
   subgroup and $e=d_p(D)\ge d_p(Q)$, the possibilities are
   $$
   \begin{array}{c|l}
   e\ge2 & H_{i,p}=1\\
   e=1,\ p\text{ odd} & H_{i,p}=1\\
   e=1,\ p=2 & H_{i,2}\text{ is constantly }1\text{ or constantly }C_2\\
   e=0 & H_{i+1,p}\cong\operatorname{Aut}(H_{i,p})\text{ periodically}.
   \end{array}                                                 \tag{3}
   $$
   In particular, if $d_p(Q)=1$ then $p\nmid|C_i|$ for odd $p$,
   and $|C_i|_2\le2$ for $p=2$. For $d_p(Q)=0$ the stronger test
   uses $D$ rather than $Q$; the only possible variation at $p$
   requires $d_p(D)=0$ and an ordinary nonconstant $p$-group tower.
3. As $Q$-modules under conjugation,
   $$
    Z(N_i)=Z(M)\times Z(H_i),\qquad C_i=Z(H_i)=Z(N_i)^Q,
    \qquad Z(M)^Q=1,\qquad H^1(Q,Z(M))=0.                    \tag{4}
   $$
   Thus the meaningful quotient $Z(N_i)/C_i$ is fixed with no
   nonidentity invariant element and every crossed homomorphism
   $Q\to Z(N_i)/C_i$ is principal. The reverse quotient would in
   general not be defined.

In particular **a nonconstant periodic orbit of nondirect finite covers
exists over $A_5$ if and only if a nonconstant ordinary automorphism
cycle of finite $p$-groups exists for some prime**. This uses the
arbitrary-base meaning of nondirect orbit. In the narrower definition
of NDL in [U2](../g19/U2_gen.md), both groups are $p$-groups and the
base is nonabelian, so $d_p(Q)\le1$ never occurs. In that definition
[Lnd3b](../g22/Lnd3b_gen.md) already precludes all NDLs.

## Proof

### 1. A relative index and a change of base

The argument adapts [O5 §1](../g11/O5_gen.md) to a kernel which need
not be the whole group. In particular $D$ need **not** be centreless.
The map $\Delta$ is a homomorphism over $Q$ with kernel $C$.
If $\Delta(x)\in H^+$ then $x\in N$, and sufficiently long iterated
commutators of $\Delta(x)$ with elements of $\Delta(P)$ vanish. Hence
the corresponding commutators of $x$ in $P$ lie in $C\le Z(P)$;
one further commutation kills them. This proves $W\le H$ by the
definition of the upper central series. Now
$|\Delta(N)H^+/H^+|=|N:W|$, proving (1). Also $M\cap Z(D)=1$:
if $x\in N$ and $[x,P]\le H$, then $x\in Z_\infty(P)$ by stabilization,
so $x\in H$.

On a periodic orbit (1) forces **both indices to be one** at every
edge. In particular
$$
 \Delta^{-1}(H^+)=H,\qquad P^+=\Delta(P)H^+,
 \qquad D\xrightarrow{\sim}D^+,\quad xH\mapsto\Delta(x)H^+ .   \tag{5}
$$
The second equality uses surjectivity of $\pi^+\Delta=\pi$.
The isomorphism is over $Q$. Identify $D$ along these maps and write
$\phi:P\to D$ for the quotient, $\rho:D\to Q$ for the induced cover.

There is an exact **change of base**:
$$
 T_D(P)\ \xrightarrow{\ \sim\ }\ T_Q(P),\qquad
 (d,f)\longmapsto(\rho(d),f),                                \tag{6}
$$
where the source uses $\phi$, and its first projection is the quotient
by $H^+$ under (5). Indeed, the displayed map is defined because
$\pi=\rho\phi$, and is injective since $M\cap Z(D)=1$. Its image
contains $\Delta(P)$. For $h=(1,f)\in H^+$ the commutator
$[h,\Delta(x)]=\Delta(f(x)x^{-1})$ lies in $H^+$, so
$f(x)x^{-1}\in H$ by (5). Thus $(1,f)\in T_D(P)$ as well. This proves
surjectivity by (5), and identifies the two projection maps by
checking them on $\Delta(P)$ and $H^+$. After one lap the induced
identification of $D$ may twist by an automorphism; all numerical
invariants used below are unaffected.

### 2. Splitting the new kernel without assuming nilpotence of the base

First,
$$
                  L^+=\Delta(L),\qquad L\cap H=1.              \tag{7}
$$
For the first assertion $\Delta(L)\le L^+$ by lower central series
inclusion. The subgroup $\Delta(P)$ is normal in $P^+$ because
$(q,f)\Delta(x)(q,f)^{-1}=\Delta(f(x))$, and $\Delta(L)$ is its
characteristic nilpotent residual: lower central series pass onto
quotients. In $P^+/\Delta(L)$ the image of $H^+$ is hypercentral,
and modulo this image the group is a quotient of $P/L$ by (5).
It is therefore nilpotent: some lower central term lies in the
hypercentre and further commutation kills it. This proves equality.
Thus on edges with (5), $|L^+|=|L|/|L\cap C|$, a second strict
obstruction if $L\cap C\ne1$. Periodicity forces $L\cap C=1$.
Any nontrivial normal subgroup contained in $H$ meets $C$: take its
first nontrivial intersection with an upper central term; commutation
with $P$ lands in the preceding, trivial intersection. Apply this to
$L\cap H$ to finish (7).

Set $B=D/\gamma_\infty(D)$, $U=P/L$, and let $\sigma:U\to B$ and
$b:D\to B$ be the natural surjections. Since $\phi(L)=\gamma_\infty(D)$,
we have $B=P/(LH)$ up to the canonical identification. By (7)
$$
          P\cong D\times_B U,\qquad \ker\sigma\cong H.         \tag{8}
$$
Indeed, the two quotient maps give an injection into the fibre
product, and the latter has order $|D||U|/|B|=|P|$. Both $U$ and
$B$ are nilpotent.

In these coordinates the cover over $B$ evolves **exactly** by
$T_B$. For $(d,f)\in T_D(P)$ the automorphism $f$ induces $c_d$ on
$D$ and an automorphism $\beta$ on $U$ since $L$ is characteristic.
These determine $f$ by (8). Conversely any $(d,\beta)$ with
$\sigma\beta=c_{b(d)}\sigma$ acts on the fibre product by
$(c_d,\beta)$, with inverse given by the inverse pair. Thus the map
$T_D(P)\to T_B(U)$ sending $(d,f)$ to $(b(d),\beta)$ is onto
(lift any first coordinate along $b$). Its kernel consists of pairs
$(d,1)$ in the $(d,\beta)$ coordinates with $d\in\gamma_\infty(D)$;
these are exactly $\Delta(L)$ since $\phi(L)=\gamma_\infty(D)$ and
$L$ acts trivially on $P/L$. By (6)–(7) this gives
$$
                         U^+\cong T_B(U)                      \tag{9}
$$
over $B$, with the first projection induced by (5). A return of $P$
preserves $H$ and $L$, so these covers return up to base relabelling.

Apply [Lnd3b, (1) and §3](../g22/Lnd3b_gen.md) to (9): whenever
$d_p(B)\ge2$ a periodic cover has $p\nmid|\ker\sigma\cap Z(U)|$.
Here its hypotheses hold even with relabelling, as the maximum
elementary subgroup order in that lemma is isomorphism invariant.
Since $U$ is nilpotent, any nontrivial Sylow $p$-subgroup of
$\ker\sigma$ would meet $Z(U)$ by the $p$-group class equation in
$U_p$ and commutation with all other Sylows. Thus $H_p=1$ for
these primes. We have $d_p(B)=d_p(D)$ since $C_p$ is nilpotent.

At all remaining primes $B_p$ is cyclic or trivial by the Burnside
basis theorem, since $B$ is a direct product of its Sylows.
The successor in (9) is the product of its local successors:
automorphisms of $U$ preserve each Sylow subgroup, and $\sigma$ and
the defining compatibility act coordinatewise. For a cyclic or
trivial $B_p$ the local successor is literally
$B_p\times\{f\in\operatorname{Aut}U_p:\sigma_p f=\sigma_p\}$
with first projection, while at the other primes $\sigma_p$ is an
isomorphism so the successor is the graph of conjugation.
Consequently (9) is direct over $B$ at every output, hence by
periodicity at every level. This argument does not assume that every
local output is a $p$-group. In (8) substituting $U\cong B\times H$
over $B$ gives $P\cong D\times H$ over $D$, proving (2).

### 3. The fixed cover and the centre

Every automorphism of $D$ over $Q$ extends to $D\times H$ by the
identity on $H$. Paired with $1\in Q$, it lies in $P^+$, so (6)
makes its action on $D$ equal to $c_m$ for some $m\in M$.
The converse holds because $\rho(m)=1$. The diagonal of $D$ over
$Q$ is therefore surjective onto $T_Q(D)$: after matching the first
coordinate, the residual automorphism is one of these inners.
Its kernel is $M\cap Z(D)=1$. A section centralizing $N$ in (2)
projects to a section centralizing $M$ in $D$, and conversely any
such section of $D$ lifts with $H$-coordinate one. This proves the
assertion about nondirectness.

Conjugation on $Z(N)$ factors through $Q$ since $N$ acts trivially
there. The formulas for $Z(N)$ and $C$ follow from (2) and
$M\cap Z(D)=1$, which also gives $Z(M)^Q=1$. For a crossed
homomorphism $u:Q\to Z(M)$, i.e.
$u(qr)=u(q)\,{}^qu(r)$, the map $x\mapsto u(\rho x)x$ is an
automorphism of $D$ over $Q$: the cocycle identity gives
multiplicativity and pointwise inversion of $u$ gives the inverse.
It fixes $M$ pointwise. By the preceding paragraph it is $c_m$
for an $m\in M$, necessarily in $Z(M)$ since it fixes $M$.
Hence $u(q)=m\,{}^qm^{-1}$ is principal. This proves (4), including
the assertion about first cohomology, without a cohomological input.

### 4. The cyclic and zero-character primes

By (6), $H^+$ is precisely the group of automorphisms of $D\times H$
over $D$. Such an automorphism restricts to $\theta\in\operatorname{Aut}H$
and sends $(d,1)$ to $(d,u(d))$ where $u(d)\in Z(H)$, because the two
original factors commute and $\theta$ is onto. All homomorphisms
$u:D\to Z(H)$ and all $\theta$ work, with postcomposition action.
Writing $A=D^{\rm ab}$ this gives
$$
 H^+\cong F_A(H):=\operatorname{Hom}(A,Z(H))\rtimes\operatorname{Aut}H
       \cong\prod_p F_A(H_p).                                  \tag{10}
$$
The last equality uses the characteristic Sylows of nilpotent $H$.
Each factor at the right is nilpotent since $H^+$ is hypercentral
in $P^+$.

Here are details excluding transfer of primes in (10), so no assumption
about the Sylows of the outputs is hidden. They parallel
[O5 §3](../g11/O5_gen.md). Fix $X=H_p$.

* If $p\mid |A|$, then $F_A(X)$ is a $p$-group. Otherwise by
  Cauchy's theorem some $\beta\in\operatorname{Aut}X$ has prime order
  $\ell\ne p$ (the module in (10) is a $p$-group). By nilpotence it
  centralizes both $\operatorname{Inn}X$ and the module. Thus
  $\beta(x)=xz_x$ with $z_x\in Z(X)$, and it fixes all central elements
  of order $p$ by using maps $A\twoheadrightarrow C_p\to Z(X)$.
  The map $x\mapsto z_x$ is a homomorphism. If nontrivial its image
  contains an element $z_x$ of order $p$, contradicting
  $x=\beta^\ell(x)=xz_x^\ell$.
* If $p\nmid |A|$ then $F_A(X)=\operatorname{Aut}X$. For nonabelian
  $X$ this is noncyclic since $X/Z(X)$ is noncyclic. It is also
  a $p$-group: a $\beta$ as above again centralizes inners, so acts
  trivially modulo $Z(X)$. Fix a surjection
  $\chi:X/Z(X)\to C_p$, and for each central $z$ of order $p$
  use the nonidentity order-$p$ automorphism
  $x\mapsto xz^{\chi(xZ(X))}$ (it fixes the centre and its powers
  add exponents). Commutation with $\beta$ and invariance of $\chi$
  give $\beta(z)=z$ by taking $\chi=1$ in additive notation.
  The previous displacement argument finishes.
* If $p\nmid |A|$ and $X$ is abelian noncyclic, take two cyclic
  summands $U,V$ with $|U|\ge |V|>1$. Opposite shears using a
  surjection $U\to V$ and an injection $V\to U$ have $p$-power
  orders and do not commute, since their composite maps $U\to V\to U$
  nontrivially. In particular $\operatorname{Aut}X$ is noncyclic.
  For odd $p$ inversion on $V$ alone fails to commute with the
  first shear, contradicting nilpotence. For $p=2$, an odd-prime-order
  $\beta$ would commute with each shift $x\mapsto xz^{\chi(x)}$
  for a central involution $z$ and a nonzero character
  $\chi:X/\langle z\rangle\to C_2$ (the quotient is nontrivial).
  Such a shift has order two and displacement set $\{1,z\}$, so
  $\beta(z)=z$. The displacement argument again excludes $\beta$.

Consequently for $p\nmid|A|$, once $H_p$ is noncyclic it stays
noncyclic, since the next Sylow contains its noncyclic automorphism
group. By periodicity it is then always noncyclic. Among primes
not dividing $|A|$ whose components are always cyclic and sometimes
nontrivial, take the largest $p$, if any. The preceding cases
contribute no foreign primes. Smaller cyclic components cannot
contribute a $p$ since $|\operatorname{Aut}C_{q^a}|=q^{a-1}(q-1)$
for $a\ge1$. Thus $|H_p|$ weakly decreases and strictly decreases
when nontrivial, impossible on return. This proves prime separation
$H_{i+1,p}\cong F_A(H_{i,p})$ in (10).

When $e=0$ this is the ordinary tower. If $e=1$ and $p$ is odd,
any $X\ne1$ gives a nontrivial module $\operatorname{Hom}(A,Z(X))$
by the nontrivial centre of a $p$-group. Inverting the module and
fixing the complement is a nonidentity involutory automorphism of
$F_A(X)$, since inversion commutes with postcomposition. It belongs
to the second successor's automorphism factor, contrary to prime
separation. For $e=1,p=2$, [Ltw3, Claim and §§1–3](../g22/Ltw3_gen.md)
applies exactly: $A$ is finite abelian of even order with cyclic
Sylow 2-subgroup and the $F_A$-orbit consists of 2-groups and
returns. Its proved classification gives only $1,C_2$. Together
with §2 this proves (3); $e\ge d_p(Q)$ follows by precomposition
along $\rho$. If every Sylow tower is constant then (2) makes the
cover orbit constant, proving the required nonconstant direction.

### 5. Sharpness and the converse over a perfect base

For $r=3,5$ take respectively $Q=S_3,A_5$ acting by permutation on
$E=\mathbf F_2^r$; let $V$ be the even-sum subspace. We claim that
$D=V\rtimes Q\to Q$ has the rigidity of part 1 with $M=V$.
Indeed $V^Q=0$ by transitivity and odd $r$. Since the action is
doubly transitive, an equivariant endomorphism of $E$ has constant
diagonal and constant off-diagonal entries. An equivariant
endomorphism of $V$ extends by zero on the complementary constant
line, so is scalar on $V$ (the all-ones matrix vanishes there).
An automorphism over $Q$ restricts to an equivariant automorphism of
$V$ since $V$ is abelian. It is therefore the identity on $V$, and
on the complement it is given by a cocycle $u:Q\to V$.

Here is an elementary proof that every such cocycle is principal.
On the stabilizer of $1$, the first coordinate $u(g)_1$ is a
homomorphism to $\mathbf F_2$. For $r=5$ it vanishes because
$A_4$ is generated by 3-cycles. For $r=3$ it extends to a character
$\lambda$ of $S_3$ (zero or sign); take $\lambda=0$ when $r=5$.
Subtract $\lambda(g)\mathbf 1$ from $u(g)$ in $E$ to obtain $u'$
whose first coordinate on the stabilizer vanishes. Choose $g_i$
with $g_i(1)=i$ and put $w_i=u'(g_i)_i$. Comparing the coordinate
$gi$ in the cocycle identity for $gg_i=g_{gi}(g_{gi}^{-1}gg_i)$
gives $u'(g)_{gi}=w_{gi}+w_i$. Thus $u'(g)=w+gw$ has even sum;
as $r$ is odd and $u(g)$ has even sum, $\lambda=0$. Adjust $w$ by
the constant vector if needed to make it even. This proves
principality, hence all relative automorphisms are conjugations by
$V$. The cover is nondirect since a direct cover with abelian
kernel would have central kernel.

For either $r$, the coinvariants of $V$ vanish: the spanning vectors
$e_i+e_j$ have the same class by double transitivity and
$(e_1+e_2)+(e_2+e_3)=e_1+e_3$ kills this class. Thus
$D^{\rm ab}=Q^{\rm ab}$, which is $C_2$ for $r=3$ and trivial for
$r=5$ (in $A_5$ each generating 3-cycle is conjugate to its inverse
by a double transposition). For $r=3$ the affine action on the four
vectors is faithful and $|D|=24$, so $D\cong S_4$.

For **any** rigid $\rho:D\to Q$ of part 1 and any finite nilpotent
$X$, the cover $D\times X\to Q$ has relative hypercentre $X$:
the hypercentre of a direct product is the product of the hypercentres
by the commutator definition, and $M\cap Z_\infty(D)=1$ by the
normal-subgroup argument in §2. Thus every relative automorphism
preserves $X$ and induces an inner $c_m$ on $D$. Matching a first
coordinate $q$ by a diagonal lift from $D$ shows that **every** pair
in the successor induces on $D$ some $c_d$ with $\rho(d)=q$,
uniquely by $M\cap Z(D)=1$. Consequently (6) holds here without a
periodicity assumption. This successor is $D\times F_{D^{\rm ab}}(X)$
over $Q$: its projection to $D$ has kernel (10), and the section
$d\mapsto(d,c_{(d,1)})$ centralizes that kernel, since all its
automorphisms send $(d,1)$ to $(d,z)$ with $z\in Z(X)$.

Taking $r=3,X=C_2$ now gives a nondirect fixed cover with
$d_2(Q)=1$ and $|C|=2$. Taking $r=5,X=D_8$ (dihedral of order
eight) gives a nondirect fixed cover with $d_2(Q)=0$ and $|C|=2$:
$\operatorname{Aut}D_8\cong D_8$ since the rotation can be sent to
itself or its inverse and a chosen reflection to any of the four
reflections, giving the dihedral action on their indices modulo four.
Thus blanket exclusion of small-character primes even from $C$ is
false for periodic covers. More generally with $r=5$ take $X$ along
any periodic ordinary $p$-group tower; $D^{\rm ab}=1$ makes the
successor exactly $D\times\operatorname{Aut}X$. Nondirectness follows
by projection to $D$, and a change in $X$ is detected by the relative
hypercentre, so nonconstancy is preserved. This proves the converse
in the claim. It does not assert existence of a nonconstant example.

### Lean-facing obstruction statements

Here `Periodic π` denotes return over the base after a positive number
of successors, `relH π = π.ker ⊓ hypercenter P`, `D π = P ⧸ relH π`,
`C π = π.ker ⊓ Subgroup.center P`, and `dp p X` is the dimension of
the mod-$p$ character group. These are interfaces, not a Lean build.

```lean
theorem no_relative_growth (h : Periodic π)
    (bad : relH π ≠ (relH (succProj π)).comap (diagonal π) ∨
      (π.ker.map (diagonal π) ⊔ relH (succProj π)) ≠ (succProj π).ker) :
    False

theorem no_odd_shared_center (h : Periodic π) (hp : p.Prime)
    (ho : p ≠ 2) (hd : 0 < dp p (D π)) (hc : p ∣ Nat.card (C π)) : False

theorem no_large_binary_shared_center (h : Periodic π)
    (hd : 0 < dp 2 (D π)) (hc : 4 ∣ Nat.card (C π)) : False

theorem no_nondirect_hypercentral_kernel (h : Periodic π)
    (hh : π.ker ≤ hypercenter P) (hnd : ¬ DirectOver π) : False
```

For the last statement $M=1$ so $D\to Q$ is an isomorphism in (2).
The cardinality obstruction in (1) can use subgroup indices and
Lagrange directly with no valuation library.

## Computational checks

[Lnd4b_check1.g](Lnd4b_check1.g) and [saved stdout](Lnd4b_check1.out)
were run from `g23` with GAP 4.16.1, using
`timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g Lnd4b_check1.g < /dev/null`.
The script starts with `ScreenSelfTest()` and uses `U2Data` from
[U2_lib.g](../g19/U2_lib.g) for the relative automorphism kernel. It
constructs the successor as the subgroup generated by the diagonal
and the entire relative automorphism kernel in the product of $Q$
and a permutation image of $\operatorname{Aut}P$. GAP's right-action
pair $(q,a)$ represents $(q,a^{-1})$ in left-composition notation.
The two generators suffice since the diagonal projects onto $Q$.

It checked (1) on twelve covers, and when both indices were one checked
residual transport and that the automorphisms over $D$ were exactly
$H^+$. Five fixed-cover checks additionally tested source and target
internal products over the same diagonal $D$, $H\cong H^+$, centre
splitting and the rigidity of the quotient. The fixed test column
marks that stronger check, not a classification of unmarked edges.

| Cover | orders of $M,M^+$ | indices in (1) | orders of $L,L^+$ | orders of $C,Z(N)$ | fixed test |
|---|---:|---:|---:|---:|---|
| $S_4\to S_3$ | 4 → 4 | 1,1 | 12 → 12 | 1,4 | yes |
| $S_4\times C_2\to S_3$ | 4 → 4 | 1,1 | 12 → 12 | 2,8 | yes |
| $S_3\times Q_8\to S_3$ | 1 → 24 | 4,6 | 3 → 36 | 2,2 | |
| $A_4\times C_3\to A_4$ | 1 → 6 | 1,6 | 4 → 12 | 3,3 | |
| $A_5\times C_3\to A_5$ | 1 → 1 | 1,1 | 60 → 60 | 3,3 | |
| $A_5\times D_8\to A_5$ | 1 → 1 | 1,1 | 60 → 60 | 2,2 | yes |
| $A_5\times Q_8\to A_5$ | 1 → 24 | 4,6 | 60 → 720 | 2,2 | |
| $\mathrm{SL}(2,5)\to A_5$ | 1 → 1 | 1,1 | 120 → 60 | 2,2 | |
| $\mathrm{SL}(2,5)\times C_2\to\mathrm{SL}(2,5)$ | 1 → 1 | 1,1 | 120 → 120 | 2,2 | |
| $\mathrm{GL}(2,3)\to S_3$ (kernel $Q_8$) | 4 → 4 | 1,1 | 24 → 12 | 2,2 | |
| $2^4\rtimes A_5\to A_5$ | 16 → 16 | 1,1 | 960 → 960 | 1,16 | yes |
| $(2^4\rtimes A_5)\times D_8\to A_5$ | 16 → 16 | 1,1 | 960 → 960 | 2,32 | yes |

The log ends with `Lnd4b CHECK1 PASS`. These are checks, not premises.

## Relevance

The small-character case for arbitrary bases is not a missing
$p$-group NDL case. Instead, relative hypercentral splitting removes
the possibility that a moving noncentral extension compensates for
shrinking central factors. All variation lies in ordinary $p$-group
towers at primes invisible to the **fixed quotient $D$**, not merely
to $Q$. Even over the single perfect base $A_5$ the remaining problem
is exactly as hard as those towers.

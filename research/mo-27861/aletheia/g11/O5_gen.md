# O5 — The hypercentral quotient and the nilpotent covers of a cycle

## Claim

**Theorem (hypercentral rigidity).** Let $G_{i+1}=\operatorname{Aut}(G_i)$
be a finite periodic tower of finite groups, allowing fixed points. Put

$$
H_i=Z_\infty(G_i),\qquad D_i=\gamma_\infty(G_i),\qquad
K_i=G_i/H_i,\qquad P_i=G_i/D_i .
$$

Here $Z_\infty$ is the last term of the ascending central series and
$\gamma_\infty$ the last term of the descending central series. Then
$H_i\cap D_i=1$, the **centreless quotient** $K_i=K$ is invariant up to
isomorphism, and all automorphisms act on it by inner automorphisms. Write
$Q=K/\gamma_\infty(K)$. The groups $G_i$ are fibre products
$K\times_Q P_i$, where $P_i\to Q$ are nilpotent covers with kernels
$H_i$. The proof below gives the exact iteration of these covers. In
particular:

* **One cyclic centre suffices for splitting.** If even one $Z(G_i)$ is
  cyclic, then $G_j\cong K\times E\times Y_j$ for all $j$, where $K$ is
  complete, $E$ is fixed and either $1$ or $C_2$, and the nilpotent groups
  $Y_j$ satisfy $Y_{j+1}\cong\operatorname{Aut}(Y_j)$ and
  $\gcd(|Y_j|,|Q|)=1$. If $E=C_2$, the Sylow $2$-subgroup of $Q$ is
  nontrivial cyclic. In particular, if a minimum-order witness to MO 27861
  is non-nilpotent, **every** member of its cycle has noncyclic centre.
* **Computational corollary.** No nonconstant periodic tower has **even
  one non-nilpotent member of order at most 511**, without any bound on
  the remaining members or on the period.

This refines O1: even the quotient by the hypercentre, not just by the
Fitting subgroup, is fixed. The proof gives three alternatives for each
prime shared by $H_i$ and $Q$: a constant $C_2$ contribution, a twisted
$2$-group of order at least $128$ with noncyclic centre of constant
exponent, or a cover of a nonabelian $p$-group that is not a direct
product over its base and satisfies a central-rank lower bound.

## Proof

We write $c_x$ for conjugation by $x$ and identify isomorphic terms on
going round the cycle. Statements about covers are invariant under change
of coordinates on the base. All groups below are finite.

### 1. Refining the monotone quotient of O1

Write $G=G_i$, $A=\operatorname{Aut}G$, $I=\operatorname{Inn}G$ and
$H(X)=Z_\infty(X)$, $D(X)=\gamma_\infty(X)$. For $U\le X$,
$U\cap H(X)\le H(U)$: intersect each upper central term with $U$ and
use the commutator definition inductively. Also
$H(G/Z(G))=H(G)/Z(G)$ by shifting the upper central series. Thus the
image of $I$ in $A/H(A)$ has order at least $|I/H(I)|=|G/H(G)|$.
Periodicity forces equality at every step. Consequently

$$
A=I H(A),\qquad I\cap H(A)=H(I),\qquad
G/H(G)\xrightarrow[\sim]{\,x\mapsto c_x H(A)\,}A/H(A).
$$

This is the hypercentral analogue of the Fitting-index argument in O1(A).
For $\alpha\in H(A)$ the commutators with $c_x$ lie in $I\cap H(A)$;
since $\alpha c_x\alpha^{-1}=c_{\alpha(x)}$, it acts trivially on
$K=G/H(G)$. Hence $A$ acts on $K$ as $\operatorname{Inn}K$, with kernel
$H(A)$ since $K$ is centreless by stabilization of the upper central series.

In fact $D(A)=D(I)=c(D(G))$. The first inclusion $D(I)\le D(A)$ follows
from lower central series inclusion, and $D(I)=c(D(G))$ because lower
central series pass to quotients. For the reverse inclusion, $D(I)$ is
normal in $A$ as it is characteristic in $I\lhd A$. In $A/D(I)$ the image
of $H(A)$ is hypercentral (images of central series remain central series)
and the quotient by that image is a quotient of the nilpotent group
$I/D(I)$. A group nilpotent modulo a hypercentral subgroup is nilpotent:
some lower central term lies in that subgroup, and further commutation
kills it in at most the upper central length. This proves the reverse
inclusion. Merely knowing $A/I$ nilpotent would not suffice here.

Thus $|D(A)|=|D(G)|/|D(G)\cap Z(G)|$. Periodicity gives
$D(G)\cap Z(G)=1$, hence $D(G)\cap H(G)=1$: any nontrivial normal
subgroup in the hypercentre meets the centre, by taking its first nontrivial
intersection with an upper central term and commuting with $G$.

### 2. An exact formula for the successor over the fixed base

Write $P=G/D(G)$, $Q=G/(D(G)H(G))=K/D(K)$, with natural maps
$\pi:P\to Q$ and $\rho:K\to Q$. Let $N=\ker\pi\cong H(G)$. The map
$G\to K\times P$ is injective by disjointness; its image is the full
fibre product $\{(k,x):\rho(k)=\pi(x)\}$, by counting orders. Both
$P$ and $Q$ are nilpotent. Under the identification,

$$
A\cong\{(k,\beta)\in K\times\operatorname{Aut}P:
             \pi\beta=c_{\rho(k)}\pi\}.
$$

Indeed an automorphism induces a unique $c_k$ on $K$ and some $\beta$ on
$P$, since both kernels are characteristic. These actions determine it,
and conversely every displayed pair and its inverse preserve the fibre
product. Here $D(A)=c(D(G))$ corresponds to $D(K)\times1$, since $D(G)$
maps onto $D(K)$ and trivially to $P$. Therefore the successor cover is

$$
P_{i+1}\cong T_Q(P):=
\{(q,\beta)\in Q\times\operatorname{Aut}P:\pi\beta=c_q\pi\}
\xrightarrow{\ (q,\beta)\mapsto q\ }Q.
\tag{1}
$$

Its kernel is $R=\{\beta\in\operatorname{Aut}P:\pi\beta=\pi\}\cong
H(A)$. In particular $Z(Q)$ lifts centrally by $q\mapsto(q,1)$, so at
**every** level $Z(P_i)\to Z(Q)$ is a split surjection. Also
$Z(G)\cong Z(P)\cap N$, since a central element projects trivially to the
centreless group $K$, and $G\to P$ is onto.

### 3. Prime separation, including possible foreign primes

Since Sylow subgroups of nilpotent groups are characteristic, (1) is a
direct product of $T_{Q_p}(P_p)$, with $P_p,Q_p$ the Sylow $p$-subgroups.
Here and in §§3–5 use $P,Q,N,R,T$ locally for one such component and its
kernel and successor, and put $C=Z(P)\cap N$. Each $T$ is nilpotent as a
factor of the next nilpotent cover. It is generated by $1\times R$ and
the image $\Delta(P)$ of $x\mapsto(\pi(x),c_x)$, since this image maps
onto $Q$.

Suppose $Q\ne1$. Then **$T$ is a $p$-group**. Indeed this is immediate if
$N=1$. Otherwise $C\ne1$ by the class equation for $P$ acting on $N$.
If $\beta\in R$ has order prime to $p$, it centralizes $\Delta(P)$ by
nilpotence of $T$, hence commutes with every inner automorphism of $P$.
Thus $f(x)=x^{-1}\beta(x)$ lies in $C$ and defines a homomorphism.
For each $u:Q\to C$ the shear

$$
\tau_u(x)=x\,u(\pi(x))
$$

is in $R$, with inverse $\tau_{u^{-1}}$, and the shears embed
$\operatorname{Hom}(Q,C)$ as a $p$-subgroup. Conjugation by $\beta$ on
them sends $u$ to $\beta u$. It must centralize them, hence fixes every
element of order $p$ in $C$ since $Q$ surjects onto $C_p$. If $f(P)$
were nontrivial it would contain such an element $f(x)$, and then
$\beta^{|\beta|}(x)=x f(x)^{|\beta|}\ne x$. Thus $\beta=1$, which proves
the assertion by Cauchy's theorem and $T/R\cong Q$.

For $Q=1$ the factor is $\operatorname{Aut}P$. If $P$ is noncyclic then
this nilpotent automorphism group is a $p$-group (G. T. Helleloid,
[*A survey on automorphism groups of finite p-groups*, Theorem 5.1](https://arxiv.org/abs/math/0610294v2),
as used in O2). It is also noncyclic: for nonabelian $P$,
$P/Z(P)$ is noncyclic; for abelian noncyclic $P$, opposite shears on two
cyclic summands do not commute, using a surjection from the larger onto
the smaller and an injection back whose composite on the larger is nonzero.

Consequently if $Q_p=1$ and $P_{i,p}$ is noncyclic anywhere, it remains
noncyclic everywhere by periodicity. Of primes outside $|Q|$ appearing in
the covers but never with noncyclic Sylow subgroup, take the largest $q$,
if any. No other factor can supply a $q$ to the successor: the factors
already treated are groups of their own prime, and a smaller cyclic
prime-power group has automorphism order $r^{a-1}(r-1)$ for $r<q$.
Thus the $q$-part strictly drops whenever nontrivial and cannot recur.
There are no such primes. This proves genuine prime separation in (1):
there is no leakage between the components. For $Q_p=1$ the nontrivial
components form independent ordinary automorphism cycles of noncyclic
$p$-groups.

### 4. Shared primes: a rank bound and direct splittings

Fix $Q=Q_p\ne1$. If $N=N_{i,p}\ne1$, the shears show that $R\ne1$,
so this holds at every level. Let
$d=\dim_{\mathbf F_p}\operatorname{Hom}(Q,C_p)$. We claim

$$
\dim_{\mathbf F_p}\Omega_1(C)\ge d\quad\text{at every level},
\qquad C=Z(P)\cap N\cong Z(G_i)_p ,
\tag{2}
$$

where $\Omega_1$ denotes the subgroup killed by $p$ in an abelian
$p$-group. The $p$-group $R$ acts on the nontrivial space $\Omega_1(C)$
and fixes some nonidentity element $z$ by orbit counting. All shears
with $u:Q\to\langle z\rangle$ commute with $R$ and with $\Delta(P)$
(they act trivially modulo $Z(P)$). They therefore give an elementary
abelian subgroup of rank $d$ in $Z(T)\cap R$. Periodicity proves (2).

Call a component **direct** if $P\cong Q\times N$ over $Q$ (projection
onto the first factor). If $Q$ is abelian, (1) gives $T=Q\times R$.
If $N\le Z(P)$, the map $q\mapsto(q,c_x)$ with $\pi(x)=q$ is well
defined, multiplicative and centralizes $R$ since $\beta(x)x^{-1}\in N$
for $\beta\in R$; again $T$ is direct. Finally, if $P=Q\times N$, then

$$
R\cong M\rtimes\operatorname{Aut}N,\qquad
M=\operatorname{Hom}(Q,Z(N)),\qquad T\cong Q\times R.
\tag{3}
$$

Indeed an element of $R$ acts by $(q,x)\mapsto(q,u(q)\theta(x))$:
its restriction $\theta$ to the kernel is invertible, so the images of
$(q,1)$ must have second coordinate in $Z(N)$. All such maps work, with
the action on $M$ by postcomposition. The section $q\mapsto(q,c_{(q,1)})$
in $T$ centralizes $R$ by this same formula. Hence directness propagates,
and by periodicity holds throughout if it occurs once.

Thus a **nondirect** component has $Q$ nonabelian and $C<N$ throughout,
so $|N|\ge p^{d+1}\ge p^3$ by (2) and the Burnside basis theorem
($Q/\Phi(Q)=Q/(Q^p[Q,Q])$, of dimension $d$, generates $Q$ on lifting
a basis). This also explains why cyclicity of a single centre forces
directness of every shared component: (2) gives $d=1$, hence $Q$ cyclic.

### 5. Direct shared primes: central exponent rigidity

Assume $Q,N\ne1$ and the component is direct. Write $m=\exp(Q^{\rm ab})$,
$Z=Z(N)$ and $B=\operatorname{Aut}N$. The next kernel is $Y=M\rtimes B$
as in (3), a $p$-group. Thus $B$ is a $p$-group at every step. If $p$
is odd, inversion on the nontrivial abelian group $M$, fixing $B$, is an
involution of $\operatorname{Aut}Y$ since it commutes with the action of
$B$. This is impossible at the next step. Thus $p=2$.

We give the exponent argument for general $p$. Let $Z[m]$ be the elements
of $Z$ killed by $m$. Directly by commuting with $M$ and $B$,

$$
Z(Y)=M^B\times W,\qquad
W=\{\alpha\in Z(B):\alpha|_{Z[m]}=1\},
\tag{4}
$$

where the restriction means the identity. Indeed the union of the values
of the maps in $M$ is $Z[m]$ since $Q$ surjects onto $C_m$. We have
**$\exp Z(Y)\le\exp Z$**. For $M^B$ this is immediate. For $\alpha\in W$,
$f(x)=x^{-1}\alpha(x)$ is a homomorphism $N\to Z$ because $\alpha$
centralizes $\operatorname{Inn}N$. It kills the elements of order $p$
in $Z$, so applying $f$ to an element of $Z$ of order dividing $p^j$
gives order dividing $p^{j-1}$ for $j\ge1$. If $\exp Z=p^b$ then
$f^j(x)$ is killed by $p^{b-j+1}$ for $1\le j\le b$, and $f^{b+1}(x)=1$.
Since all the correction terms are central, induction by Pascal's identity
gives

$$
\alpha^t(x)=x\prod_{j=1}^{t} f^j(x)^{\binom tj}.
$$

For $t=p^b$ and $1\le j\le b$,
$v_p\binom{p^b}{j}\ge b-v_p(j)\ge b-j+1$ by
$j\binom{p^b}{j}=p^b\binom{p^b-1}{j-1}$. Hence $\alpha^{p^b}=1$,
proving the inequality. The exponent is therefore **constant** around
the component cycle.

If $\exp Z\le m$, then $|M|\ge |Z|$ by pulling back along $Q\to C_m$.
Thus $|Y|\ge |N||\operatorname{Out}N|$ at every level. Periodicity forces
all outer groups trivial. A nonabelian finite $p$-group has a non-inner
automorphism by W. Gaschütz, *Nichtabelsche p-Gruppen besitzen äußere
p-Automorphismen*, J. Algebra 4 (1966), 1–2. A nontrivial abelian group
with no nonidentity automorphism is $C_2$ (use inversion, then linear
automorphisms in exponent two). Thus $N=C_2$, and $|Y|=2^d=2$ forces
$Q$ cyclic.

Otherwise $\exp Z>m$ throughout. Equation (4) then forces
$\exp W=\exp Z$ since $\exp M^B\le m$, while $M^B\ne1$ by the $p$-group
action on $M$. Thus **every successor centre $Z(Y)$ is noncyclic**.
The small computation below shows in this alternative that every $N$ has
order at least $128$.

### 6. Conclusions

Revert to full $K,Q,P_i,H_i$. If every component is direct then the
product of the splittings identifies $P_i\cong Q\times H_i$ over $Q$,
so $G_i\cong K\times H_i$ by the fibre product. Here $K$ is complete:
any automorphism on its direct factor extends by the identity and must
act innerly on $G_i/H_i$ by §1.

If one centre is cyclic, all shared components are direct by §4 and have
cyclic kernel centre at that level. By §5 the only possible shared factor
is the constant $E=C_2$ at $p=2$ with $Q_2$ cyclic. All other nontrivial
kernels comprise $Y_i$, the product of the independent cycles of §3.
Their primes are outside $|Q|$, and taking automorphisms of their product
is componentwise since the Sylow subgroups are characteristic. If the
original cycle is nonconstant then so is this nilpotent cycle, since the
other factors are fixed. If $G_0$ is non-nilpotent, $K\ne1$ (a finite
group equal to its hypercentre is nilpotent), so $|Y_0|<|G_0|$. This proves
the minimum-order assertion.

For the computational corollary, suppose one non-nilpotent member $G$ has
order at most $511$. Its nontrivial centreless quotient $K$ has order at
least $6$, so $|H|\le85$. In a nondirect component $|Q_p|,|H_p|\ge p^3$
by §4. For odd $p$ this gives $|G|\ge p^6>511$. For $p=2$ it gives
$|K|\le63$, but no such centreless $K$ has a nonabelian Sylow $2$-subgroup
in its largest nilpotent quotient (check below). Thus all components are
direct and $K$ is complete. By §5 and the twist check below, the only
possible shared kernel is the constant $C_2$.

No independent odd factor is possible: no noncyclic odd $p$-group of
order at most $85$ has $p$-group automorphism group (check below).
An independent $2$-factor would have size at least $4$, forcing
$|K|\le127$ and $Q_2=1$, hence odd abelianization of $K$. No such
nontrivial complete group exists in this range (check below). Thus there
are only fixed factors, and the tower is constant. In particular the
argument does **not** assume the successor has order at most $511$.

## Computational checks

All programs below are GAP 4.16.1 scripts in this directory. The two small
checks are the only computations used in the proof; the two large census
runs independently measure the structural filters.

* `O5_check_bounds.g` / `O5_check_bounds.out`: enumerated all groups of
  orders $2$ through $127$ (1,267 IDs), skipping prime powers in the
  centreless test since nontrivial $p$-groups have nontrivial centre.
  Of the 95 centreless groups, 38 had order at most 63 and none of those
  had a nonabelian $2$-part in $K/\gamma_\infty(K)$. Of all 95, 14 had odd
  abelianization and none of those had automorphism order $|K|$. For odd
  noncyclic $p$-groups of order at most 85 the possible orders are
  $9,27,81,25,49$; all 21 IDs failed the $p$-group automorphism test.
* `O5_check_twist.g` / `O5_check_twist.out`: examined all 340 groups of
  orders $2,4,8,16,32,64$. In the second alternative of §5, $Z$ must be
  noncyclic with exponent $>m\ge2$ and $B$ a $2$-group. There were 57
  eligible groups and 73 pairs with powers of two $2\le m<\exp Z$.
  For each, the program enumerates the elements of $Z(B)$ that fix every
  element of $Z[m]$, computing $\exp W$ as their maximum order since this
  is a $2$-group. In only eight cases was $\exp W>m$; in **none** was
  $\exp W\ge\exp Z$. This computation uses only the exponent of the twist,
  not its rank or its other invariant factors. It proves the claimed
  lower bound of $128$ for this alternative.
* `O5_check.g` / `O5_check.out`: on all 92,804 SmallGroups IDs through
  order 511 there were 29,158 non-nilpotent groups, 28,437 with nontrivial
  centre. Of these, 1,037 failed $D\cap H=1$ and a further 22,862 failed
  the necessary surjectivity $Z(P)\to Z(Q)$ (22,823 with abelian $Q$,
  39 with nonabelian $Q$). These two tests alone leave **4,538**. The
  program tests surjectivity, not splitting, by comparing the index of
  $Z(P)N$ in $P$ to the index of $Z(Q)$ in $Q$.
* `O5_check_cyclic.g` / `O5_check_cyclic.out`: independently enumerated
  the same range. Of 6,263 non-nilpotent groups with nontrivial cyclic
  centre, the first failures were disjointness (524), wrong shared prime
  or kernel or base (4,575), wrong split $2$-part (289), impossible
  independent Sylow factor (675), and incomplete quotient (191).
  The split test here requires that the $2$-part of $P$ for a shared
  $C_2$ kernel be abelian of exponent $|Q_2|$, necessary for
  $Q_2\times C_2$ with $Q_2$ nontrivial cyclic. The nine survivors were
  checked directly by `IdGroup(AutomorphismGroup(G))`; each was fixed,
  with hypercentre of order two:

  ```text
  (12,4) (40,12) (48,48) (84,7) (108,26)
  (220,7) (240,189) (312,45) (432,533)
  ```

To reproduce from this directory in PowerShell (Cygwin GAP), run one
script at a time and require the final `DONE` in each transcript:

```powershell
$d = '/cygdrive/c/' + ($PWD.Path.Substring(3) -replace '\\','/')
foreach ($s in 'O5_check_bounds','O5_check_twist','O5_check','O5_check_cyclic') {
  & "$env:LOCALAPPDATA\GAP-4.16.1\runtime\bin\bash.exe" --login -c "cd '$d' && timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g '$d/$s.g' < /dev/null > $s.out 2>&1"
  Get-Content "$s.out" -Tail 1
}
```

## Relevance

O1 fixes the Fitting quotient and gives nilpotent outer groups. Here
the remaining data are nilpotent covers with hypercentral kernels.
Even without size bounds, a non-nilpotent cycle with one
cyclic centre would already yield a smaller nilpotent witness. Combining
the splitting with O2 also excludes nonconstant cycles **all of whose
centres are squarefree**, in any period: the independent nilpotent Sylow
factors then have prime centres at every step. The finite bound above
applies separately to each non-nilpotent member, unlike an induced-graph
search bounded simultaneously at every step. Larger nondirect covers and
large independent or twisted $p$-groups are not ruled out.

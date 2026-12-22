# P1 — Elementary centres force a large third central layer

## Claim

Let $P_{i+1}\cong\operatorname{Aut}(P_i)$ be a nonconstant periodic orbit of
finite $p$-groups. If **even one centre is elementary abelian**, all are.
Choose $P$ of maximum order on the orbit and, among those, of maximum
centre order. Write $c=\operatorname{cl}(P)$, $F=\Phi(P)$, $Z=Z(P)$,
$B=Z_2(P)$, $J=Z_3(P)$ (upper central series), and

$$
d=\log_p|P:F|,\quad r=\log_p|Z|,\quad u=\log_p|B:Z|.
$$

Then **$c\ge5$, $\log_p|P|-c\ge5$, and $|P|\ge p^{11}$.** More precisely,

$$
r\ge2,\qquad u\ge r(d-1)+1,\qquad B\le F=C_P(B).
$$

With $h=\log_p|F:BF^p[F,P]|$ and $v=\log_p|J\cap F:B|$ we have

$$
h\ge1,\qquad
v\ \ge\ (d-1)u-r\binom d2+rh-r+1
\ \ge\ rh+\frac{rd(d-3)}2+d\ \ge\ 2.
\tag{1}
$$

In particular, an elementary-centre orbit contained in classes at most
four is impossible, **even if the prime, generator rank and exponent of
the groups are unrestricted**. The obstruction also applies to the
nonconstant Sylow orbits of a nilpotent cycle by O2, §1. It makes no
assertion that a general $p$-group has at least its own order in automorphisms.

## Proof

Use $[x,y]=x^{-1}y^{-1}xy$, $A=\operatorname{Aut}(P)$,
$I=\operatorname{Inn}(P)\cong P/Z$, and $V=P/F$. We use the Burnside
basis theorem in its usual form $F=P^p[P,P]$, with any lifts of a basis
of $V$ generating $P$. In particular $d$ is the minimum generator number.
Write $\operatorname{Out}(X)=\operatorname{Aut}(X)/\operatorname{Inn}(X)$.
We identify successive terms up to isomorphism.

### 1. Propagation and choice of the extremum

No member is cyclic: if its predecessor has cyclic automorphism group,
its inner group is cyclic, so the predecessor is abelian. A noncyclic
abelian $p$-group has noncommuting shears between two cyclic factors
(use a surjection from the larger to the smaller and an injection back;
their composite on the larger is nonzero). Thus all predecessors would
be cyclic, impossible since the order of a nontrivial cyclic $p$-group
decreases under $\operatorname{Aut}$. The identity is fixed. Also no
member can be fixed up to isomorphism in a nonconstant periodic orbit.

For this paragraph take any member $P$ with $Z$ elementary abelian.
It cannot be abelian, since then $A=\mathrm{GL}(d,p)$ with $d\ge2$ is
not a $p$-group (use a scalar of order $>1$ for odd $p$, or a matrix of
order three on a plane for $p=2$). Put $W=Z\cap F\ne1$: the last nonzero
lower central term is contained in $Z\cap[P,P]$. Each $f:V\to W$ linear
gives an automorphism $\tau_f(x)=x f(xF)$, with inverse $\tau_{-f}$.
Conjugation by $\alpha\in A$ acts on this space by
$f\mapsto \alpha_W f\alpha_V^{-1}$. Thus for $\alpha\in Z(A)$ the two
induced maps are the same scalar (apply $\alpha_W f=f\alpha_V$ to all
matrix units); that scalar is $1$ because $A$ is a $p$-group. Also
$\alpha$ commutes with all inner automorphisms, whence
$\alpha(x)x^{-1}\in Z$ by conjugating the inner automorphism of $x$.
It lies in $F$ by the trivial action on $V$, hence in $W$, which
$\alpha$ fixes pointwise. Thus $\alpha^p=1$. This proves propagation;
in particular all members are nonabelian.

Now choose the specified extremum $P$. We have

$$
|\operatorname{Out}(P)|\le p^r,\quad
|\operatorname{Out}(P)|=p^r\ \Longrightarrow\ |Z(A)|\le p^r,
\tag{2}
$$

by $|A|=|P|\,|\operatorname{Out}(P)|/p^r$. If $Z\not\le F$, a central
element of order $p$ outside $F$ splits off: take a maximal subgroup $H$
avoiding it. In $P=H\times C_p$, $H$ is nonabelian. The upper and lower
shear groups from $\operatorname{Hom}(C_p,Z(H))$ and
$\operatorname{Hom}(H,C_p)$ have orders $p^{r-1}$ and $p^{d(H)}$.
Their ordered products are distinct modulo $I$: if an upper shear is
an inner automorphism times a lower shear, comparing on $C_p$ forces the
upper shear trivial, then projecting the image of $H$ to $C_p$ forces
the lower shear trivial. So $|\operatorname{Out}(P)|\ge p^{r+1}$,
contrary to (2). Hence $Z\le F$.

Consequently $T=\{\tau_f:f\in\operatorname{Hom}(V,Z)\}$ has order
$p^{rd}$. If $A$ acts trivially on both $V$ and $Z$, then $T\le Z(A)$
by the conjugation formula. Since $d\ge2$, (2) forbids equality of the
outer order with $p^r$ in that situation.

If $r=1$ and $c=2$, the class-two lemma in
[`O2_gen.md`, §2](../g10/O2_gen.md) gives strict growth except for $D_8$
and modular $2$-groups $M_a$, $a\ge2$. The former is fixed, the latter
have centre of order $2^a$. If $r=1$ and $c\ge3$, Müller's theorem
as proved in M. Singh and R. Garg,
[*A direct proof of Müller's result on automorphisms of finite p-groups*,
Arch. Math. 119 (2022), 563–567](https://doi.org/10.1007/s00013-022-01792-4),
says that the kernel on $V$ modulo $I$ is a nontrivial $p$-group
(the excluded elementary abelian and extraspecial groups have class
at most two). Thus (2) forces equality and trivial action on $V$; the
action on $Z$ is already trivial since $|\operatorname{Aut}(C_p)|=p-1$.
This too is impossible. Hence $r\ge2$.

### 2. The second central layer

For $b\in B$, the homomorphism $x\mapsto[b,x]$ takes values in $Z$
and kills $F$ since $Z$ has exponent $p$. Thus $[B,F]=1$, $B^p\le Z$,
and $B/Z$ embeds as a subspace $U\le\operatorname{Hom}(V,Z)$ of
dimension $u$. Under the inner action this corresponds to $I\cap T$:
an inner automorphism is central exactly when its conjugator belongs to
$B$. Hence $|IT/I|=p^t$ for $t=rd-u$. If $t\ge r$, (2) forces equality
and $A=IT$; these factors fix $V,Z$ pointwise, a contradiction. So

$$
t<r,\qquad u\ge r(d-1)+1.
\tag{3}
$$

For any nonzero vector in $V$, the maps vanishing on it have codimension
$r$. Thus $U$ has zero common kernel, i.e. $C_P(B)=F$. To see $B\le F$,
let $Y=BF/F$ have dimension $l$. Restrict $U$ to $Y$: the resulting
maps arise from the alternating commutator pairing on $Y\times Y$,
well defined since $[B,F]=1$. Their dimension is at most $l$, and
zero if $l=1$. The full restriction onto $\operatorname{Hom}(Y,Z)$
is surjective by extending a basis. Therefore $l=1$ would give
$t\ge r$ and $l\ge2$ would give $t\ge l(r-1)\ge r$. This proves $B\le F$,
so $B$ is abelian. In particular $c\ge3$.

### 3. Lifting shifts with a variable correction on the Frattini subgroup

The key count allows an automorphism to move $F$ **by central values**,
instead of requiring pointwise fixation. Take $D=B$ or $D=Z$, put

$$
h_D=\log_p|F:DF^p[F,P]|,\qquad
L_D=\operatorname{Hom}(F/DF^p[F,P],Z).
$$

Choose generators $x_1,\ldots,x_d$ lifting a basis of $V$. For
$a_1,\ldots,a_d\in B$ and $f\in L_D$, prescribe

$$
x_i\longmapsto x_i a_i,\qquad y\longmapsto y f(y)\quad(y\in F).
\tag{4}
$$

The second map is a central automorphism of $F$ fixing $D$ pointwise
(inverse obtained by negating $f$). To check extension, use a presentation
with the multiplication table of $F$, the conjugation action of the $x_i$
on $F$, the $x_i^p\in F$, and the $[x_i,x_j]\in F$ for $i<j$.
This is a presentation: its copy of $F$ is normal by the conjugation
relations, the quotient is elementary abelian of order at most $p^d$,
and it maps onto $P$ of order $|F|p^d$.

Conjugation relations hold since $[B,F]=1$ and $f$ kills $[F,P]$.
The remaining conditions are

$$
\begin{aligned}
f(x_i^p)&=a_i^p[a_i,x_i]^{\binom p2},\\
f([x_i,x_j])&=[a_i,x_j][x_i,a_j].
\end{aligned}
$$

Indeed all the added commutators are central and $[B,B]=1$.
These are homomorphism equations in the abelian parameter group
$B^d\times L_D$, with values in $Z$ (including for $p=2$).
Their common kernel has size at least

$$
p^{d(u+r)+rh_D-r(d+\binom d2)}=p^{du+rh_D-r\binom d2}.
\tag{5}
$$

The resulting maps are automorphisms, since they are invertible on $F$
and the identity modulo $F$. Distinct tuples give distinct automorphisms.
They form a subgroup $K_D$: compositions still have form (4), because
$B$ is preserved, both maps fix $Z$, and the two corrections on $F$ add;
closure and finiteness suffice. All fix $V$ and $Z$.

Take $D=B$, so $h_D=h$. An inner automorphism in $K_B$ has conjugator
in $J$ because it acts trivially modulo $B$, and in $F$ because it fixes
$B$. Thus $|I\cap K_B|\le p^{u+v}$. By (5),

$$
|IK_B/I|\ge p^m,\qquad
m=(d-1)u-r\binom d2+rh-v.
\tag{6}
$$

If $m\ge r$, (2) forces equality and $A=IK_B$, again impossible by
the trivial actions on $V$ and $Z$. Hence $m\le r-1$, giving the first
inequality for $v$ in (1); substitution of (3) gives the second.

### 4. Eliminating classes three and four

The group $J/B$ is elementary abelian: $jB$ maps injectively via
$x\mapsto[j,x]Z$ into $\operatorname{Hom}(P,B/Z)$ since $B/Z$ is
central in $P/Z$ and elementary abelian. If $c\le4$, then $P'\le J$,
and $P/B$ has class at most two with derived subgroup of exponent
dividing $p$. Therefore $[x^p,y]\in B$ for all $x,y$, giving $P^p\le J$.
Thus $F\le J$, $F^p[F,P]\le B$, and $h=v=\log_p|F:B|$.

For $d\ge3$, (1)'s already proved bound
$v\ge rh+rd(d-3)/2+d$ contradicts $h=v$. For $d=2$ the bound reads
$v\ge r(h-1)+2$, impossible when $v=h\ge1$. This leaves $d=2$, $F=B$;
then $P'\le B$ implies $c=3$. The space $F/Z$ is generated by
$x_1^p Z,x_2^p Z,[x_1,x_2]Z$ (modulo $Z$ these elements are central
and killing them leaves an elementary abelian quotient). So
$3\ge u\ge r+1$, forcing $r=2,u=3$. Now use (5) with **$D=Z$**:
$F^p[F,P]\le Z$ gives $h_Z=u=3$. We obtain $|A|\ge p^{6+6-2}=p^{10}$,
but $|P|=p^{d+u+r}=p^7$. This contradiction proves $c\ge5$.

### 5. Numerical consequences

Now $F/B\ne1$. In $P/B$ its nontrivial normal subgroup $F/B$ has a
quotient of order $p$ on which $P/B$ acts trivially: act on the dual of
its nonzero Frattini quotient, where the number of fixed vectors is
divisible by $p$ by orbit counting. Hence $h\ge1$. The right side in
(1) is at least two for $d=2$, and at least $r+d$ for $d\ge3$.
Thus $|J|\ge p^{r+u+v}\ge p^7$. The group $P/J$ has class $c-3\ge2$,
so has order at least $p^{c-2}$ (its abelianization needs at least two
generators and each further nontrivial lower central factor contributes
at least $p$). This gives $|P|\ge p^{c+5}$.

### 6. Excluding the borderline order by shifts one layer deeper

If $|P|=p^{10}$, the bounds on $|J|$ and $|P/J|$ are sharp:
$c=5$, $r=d=v=2$, $u=3$, $h=1$, $J\le F$. Put $S=P/B$, $H=J/B$.
Then $|S|=p^5$, $H=Z(S)$ is elementary of order $p^2$, $|\Phi(S)|=p^3$,
and $S/H$ is nonabelian of order $p^3$. In particular
$\Phi(S)/H=\Phi(S/H)=(S/H)'$ has order $p$: a nonabelian group of
order $p^3$ has centre and derived subgroup of order $p$, and elementary
abelian quotient by its centre. Also

$$
\Phi(S)^p[\Phi(S),S]=H
$$

by $h=1$ and the fact that the left side is contained in $H$.

For $p=2$, choose $xH$ of order four
(otherwise the quotient would be abelian), and $yH$ outside its cyclic
subgroup. Then $x,y$ generate $S$ since $H\le\Phi(S)$, and
$[x,y]\in x^2H$ by the nontrivial inversion action on the cyclic
subgroup in $S/H$. Thus $\Phi(S)=\langle x^2,H\rangle$ and
$[x^2,y]=[x,y]^2=x^4$ because $[x,y]$ commutes with $x$.
It follows that $\Phi(S)^2[\Phi(S),S]=\langle x^4\rangle$ has order
at most two, since $x^4\in H$. This contradicts the displayed equality.

For odd $p$, choose generators $x,y$ of $S$ and put $w=[x,y]$.
Then $\Phi(S)=\langle w,H\rangle$, so
$H=\langle w^p,[w,x],[w,y]\rangle$. Write $x^p=w^i z$,
$y^p=w^j z'$ with $z,z'\in H$. If $p\nmid i$, then $[w,x]=1$ since
$[x^p,x]=1$. Now $[y^p,x]=1=w^{-p}$: in this class-three group
$[y^p,x]=[y,x]^p[y,x,y]^{\binom p2}$ and the last factor is trivial
since $H$ has exponent $p$. This would leave just one generator of $H$.
Symmetrically $p\nmid j$ is impossible, so $x^p,y^p\in H$. The same
commutator formula gives $w^p=1$, hence $H=\langle[w,x],[w,y]\rangle$.

Now write $x,y$ for lifts to $P$ and $w=[x,y]$, $a=[w,x]$, $b=[w,y]$
in $P$. We have $F=\langle w,J\rangle$, $J=\langle a,b,B\rangle$,
$x^p,y^p\in J$, $w^p\in B$. Moreover $J$ is abelian since $[B,F]=1$
and $[a,b]\in[\gamma_3(P),\gamma_3(P)]\le\gamma_6(P)=1$ by the
lower central commutator inequality. Also $J^p\le Z$: for instance,
$a^p\equiv[w^p,x]\equiv1\bmod Z$ since $[w,x,w]\in Z$ and $w^p\in B$.
Here $[J,F]\le Z$ since $J/B$ maps by commutation into
$\operatorname{Hom}(P,B/Z)$, annihilating $F$. The same power calculation
holds for $b$, and $B^p\le Z$.

For $t,q\in J$ send $x\mapsto xt$, $y\mapsto yq$, and fix $B$
pointwise. The necessary images of $w,a,b$ are $wk,a l,b m$ where

$$
k=[x,q][w,q][w,t][t,y]\in B,\qquad
l=[w,t][k,x]\in Z,\qquad m=[w,q][k,y]\in Z.
$$

These follow by expanding $[xt,yq]$, $[wk,xt]$, $[wk,yq]$, using
$[J,F]\le Z$, $[J,J]=1$ and $[B,F]=1$. All three expressions are
homomorphisms of the parameters $J^2$: commutators of $J$ with a fixed
element of $P$ lie in $B$ and are centralized by $J$.

Use the presentation with $x,y,w,a,b$, the multiplication table of $B$,
their actions on $B$, all pairwise commutators, and the five $p$th
powers, written in later generators and $B$. It presents $P$: modulo
the normal copy of $B$ each successive generator is central modulo
the later ones with order at most $p$ there, giving order at most
$p^5|B|=|P|$. All actions on $B$ are unchanged. The commutators defining
$w,a,b$ hold by construction; those of $a,b$ with $x,y,w$ are in $B$
and unchanged since $J$ is abelian and $[B,F]=1$, and $[a,b]=1$ is
preserved. The $p$th powers of $a,b$ are unchanged. Thus only three
relations remain, for $x^p,y^p,w^p$.

Each gives one homomorphism equation with values in $Z$. Indeed,
$(xt)^p x^{-p}$ is a homomorphism in $t$ because it is a product of
conjugates in the abelian group $J$. Modulo $Z$ it is trivial:
$t^p\in Z$, $[t,x]\in B$, $B^p\le Z$ and $p\mid\binom p2$.
The right side of the $x^p$ relation is in $J$ and changes by a product
of powers of $l,m$. The same holds for $y^p$. Finally $(wk)^p=w^p k^p$
with $k^p\in Z$ and $w^p\in B$ fixed. Hence at least
$|J|^2/|Z|^3=p^8$ choices extend to distinct automorphisms (invertibility
follows from the identity on $V$). At most $|F/Z|=p^6$ of them can
belong to one outer coset, since their pairwise quotients fix $B$
and $C_P(B)=F$. Thus they represent at least $p^2$ outer classes.
All fix $V,Z$ pointwise, contradicting (2) as in §1. This excludes
$|P|=p^{10}$ and proves the claim.

## Computational checks

The adjacent `.out` files are actual GAP 4.16.1 transcripts. These are
checks, not premises of the proof. Reproduction from this directory,
using the installed Cygwin GAP under PowerShell:

```powershell
$d = '/cygdrive/c/' + ($PWD.Path.Substring(3) -replace '\\','/')
$env:TERM = 'xterm'
foreach ($test in 'P1_check','P1_check_layers','P1_check_border') {
  & "$env:LOCALAPPDATA\GAP-4.16.1\runtime\bin\bash.exe" --login -c "cd '$d' && timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g '$d/$test.g' < /dev/null > $test.out 2>&1"
  if ((Get-Content "$test.out" -Tail 1) -ne 'DONE') { throw $test }
}
```

**Induced graph (`P1_check.g`).** For every nontrivial SmallGroup in the
indicated ranges, retain it if its automorphism order is a power of the
same prime, including $p^0$. For $p=2$ use the existing GAP order census
`../../search/out/ag_*.txt` with a check of every row ID against
`NrSmallGroups`, recomputing cyclic groups, which the census skipped.
Compute odd-prime orders from scratch. Recompute **every** image in range,
check its order, and identify it via `IdGroup` on a permutation
representation. Follow all edges until repetition or exit. Counts below
omit the trivial input, included separately as a fixed vertex in each run.

| Prime | Bound | All inputs | $p$-group Aut | Images in range among those | Nontrivial fixed vertices |
|---:|---:|---:|---:|---:|---|
| 2 | 256 | 58,760 | 56,791 | 149 | $(8,3)=D_8$ |
| 3 | 729 | 594 | 30 | 0 | none |
| 5 | 625 | 23 | 0 | 0 | none |

No nonconstant cycle occurs in these induced graphs. The log gives the
full image-order histograms, including out-of-range images; an exit does
not exclude a later return through larger groups. The run also checks
class-three elementary centres of rank at least two. At order 128 the
16 nonsplit cases $t<r$ all have $d=2$ and pass the $p^{10}$ divisibility
test from §4.

**Layer count (`P1_check_layers.g`).** Among the same inputs there are
52,927 nonabelian groups with elementary centre, of which 51,063 have
$p$-group Aut. The run checks $|P|\mid|A|$ in classes at most four and
directly checks propagation in 203 images (all eligible odd-prime
inputs, and eligible $2$-groups through 64 or with $|A|\le|P|$).
Among rank-at-least-two centres contained in $F$, exactly 52 groups
have $t<r$: 16 of class three at order 128 and 36 of class four at
order 256. All pass $B\le F=C_P(B)$, (6) and $h=v$. An extra confluent
presentation of order $3^9$ gives $(c,d,r,u,h,v,m)=(4,2,2,4,1,1,3)$,
with $|\operatorname{Out}|=17496$ divisible by $3^3$; this example's
Aut is not a $3$-group. The transcript's initial syntax warning is from
assigning the shared `P1Census` reader inside a GAP input stream; the
reader ran through order 256 and the script reached `DONE`.

**Borderline (`P1_check_border.g`).** The four auxiliary order-32 groups
passing the shape tests in §6 have SmallGroups indices $9,10,13,14$,
all with $h=2$. The odd borderline is nonvacuous as a layer profile:
a consistent polycyclic presentation at $p=5$ realizes
$(|P|,c,d,r,u,h,v)=(9765625,5,2,2,3,1,2)$. The script verifies the
commutator formulas and checks 81 pairs of shifts as bijective group
homomorphisms, including every single generator direction in $J^2$.
It does not claim the constructed group is periodic.

## Relevance

The size of the induced action on $V$ is not by itself a cycle test:
see [Helleloid–Martin, Theorem 1.1](https://www.sciencedirect.com/science/article/pii/S0021869307000142)
for asymptotic families with $p$-group automorphism groups, and
[Helleloid's survey, §§4–5](https://arxiv.org/abs/math/0610294v2)
for constructions and examples. Here the maximum-order and then
maximum-centre choice makes an equality step with trivial actions
on $V,Z$ just as fatal as strict growth. This strengthens the
class-two/prime-centre alternative from O2 for elementary centres.

The remaining configuration is strongly Frattinian:
$B\le Z(F)$ and $C_P(B)=F$ give $C_P(Z(F))=F$. Thus one cannot simply
apply the elementary-centre result of [Fernández-Alcober–Thillaisundaram,
§3](https://arxiv.org/abs/1508.00725), which assumes the opposite.
Compare [Abdollahi–Ghoraishi, Lemmas 2.2–2.3](https://arxiv.org/abs/1110.6888)
for counting derivations. In (4)–(6) allowing the correction on $F$
adds $rh$ to the count and is what excludes the remaining class-four
case. The argument does not decide orbits with no elementary centre
or arbitrary higher-class orbits.

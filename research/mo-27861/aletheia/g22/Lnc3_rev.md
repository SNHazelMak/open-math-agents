# Lnc3 — a class-three local non-increase screen

## Claim

Let $\pi:P\twoheadrightarrow Q$ be a surjection of finite groups (a
cover), $N=\ker\pi$, and $c_q(x)=qxq^{-1}$. Define

$$
R(P,\pi)=\{f\in\operatorname{Aut}P:\pi f=\pi\},\qquad
T_Q(P)=\{(q,f)\in Q\times\operatorname{Aut}P:\pi f=c_q\pi\}.
$$

The successor is $T_Q(P)$ with its first projection to $Q$. Call the
edge locally non-increasing if $|T_Q(P)|\le |P|$. Write
$\rho=|R(P,\pi)|/|N|$ and $S(m,i)=\operatorname{SmallGroup}(m,i)$.
The following are finite, computer-assisted results.

1. **All covers in the indicated orders.** Take one representative $P$
   of each isomorphism type and count every normal subgroup $N$ separately,
   not modulo automorphisms. Require $Q=P/N$ to have nilpotency class
   **at least three** and order as shown. The counts by exact class are

$$
\begin{array}{c|c|rr|r|r}
|P| & |Q| & \text{class }3 & \text{class }4 & \#(P,N)&\min\rho\\\hline
32  &16       &17&0&17&2\\
64  &16,32    &406&17&423&2\\
243 &81       &61&0&61&3\\
729 &81,243   &2051&85&2136&3
\end{array}
$$

   Thus all 2,637 pairs, including the 2,535 with quotient of class
   exactly three, satisfy

$$
|R(P,\pi)|>|N|. \tag{1}
$$

2. **Failure of the section construction at order 128.** Put
   $N=D_8=S(8,3)$ and $B_j=S(16,j)$ for $j=7,8,9$, respectively
   $D_{16},SD_{16},Q_{16}$ (dihedral, semidihedral, generalized
   quaternion). For **every** surjection
   $\alpha:B_j\twoheadrightarrow\operatorname{Aut}N\cong D_8$ form
   $P=N\rtimes_\alpha B_j$ with the standard projection and section
   $s$. There are two surjection classes for each $j$ under conjugation
   by $\operatorname{Aut}N$. Their multisets of SmallGroups indices are

$$
\begin{array}{c|c}
Q & i\text{ for }P\cong S(128,i)\\\hline
D_{16} &351,\ 351\\
SD_{16}&354,\ 361\\
Q_{16} &364,\ 364
\end{array}\tag{2}
$$

   In every case $\alpha(Q')$ has order two and

$$
|R(P,\pi)|=32=4|N|. \tag{3}
$$

   For at least one $q\in Q$ the following map is not an endomorphism:

$$
\psi_q(ns(x))=n\,s(qxq^{-1})\qquad(n\in N,\ x\in Q). \tag{4}
$$

3. **Complete split-action censuses.** For each indicated $Q$ take one
   $N$ of each isomorphism type of the specified order, and **all**
   homomorphisms $\alpha:Q\to\operatorname{Aut}N$ with
   $\alpha(Q')\ne1$, modulo conjugation by $\operatorname{Aut}N$ only.
   Count action classes, not isomorphism types of the resulting groups
   or covers. The entries count the exact ratios $\rho$ for the
   semidirect products with their natural projections.

   For $|N|=16$ and the three class-three bases of order 16:

$$
\begin{array}{c|rrrr|r}
Q &\rho=4&8&16&32&\text{total}\\\hline
D_{16}  &50&64&44&16&174\\
SD_{16} &50&63&41&16&170\\
Q_{16}  &46&66&38&16&166\\\hline
\text{total}&146&193&123&48&510
\end{array}\tag{5}
$$

   For $|N|=27$ and the four class-three bases of order 81:

$$
\begin{array}{c|rrr|r}
Q &\rho=9&18&54&\text{total}\\\hline
S(81,7) &24&40&8&72\\
S(81,8) &24&46&2&72\\
S(81,9) &24&42&6&72\\
S(81,10)&24&48&0&72\\\hline
\text{total}&96&176&16&288
\end{array}\tag{6}
$$

None of these covers gives a locally non-increasing edge.

## Proof

The first projection of $T_Q(P)$ is onto: if $\pi(y)=q$, then
$(q,c_y)$ is a lift. Its kernel is $1\times R(P,\pi)$. Consequently

$$
|T_Q(P)|=|Q|\,|R(P,\pi)|,\qquad |P|=|Q|\,|N|,\qquad
\frac{|T_Q(P)|}{|P|}=\rho. \tag{7}
$$

The ratios telescope to one around any periodic orbit of covers, so
some edge must have $\rho\le1$.

**Quotient census.** Every cover with kernel $N$ differs from the
natural quotient by an isomorphism of its target, which leaves $R$
unchanged. The census runs over `SmallGroup(m,i)` for every catalogue
index at the four source orders, then `NormalSubgroups(P)`, retaining
the stated indices and quotient classes. No class above four can occur:
a group of order $p^a$ here has class at most $a-1$, with $a\le5$.
Equivalently, in these source orders one can require $N\ne1$ and
$\gamma_3(P)\not\le N$: the third lower central subgroup maps onto
$\gamma_3(P/N)$, and a quotient of class at least three has order at
least $p^4$.

One count of $R$ takes the kernel of the action of
$\operatorname{Stab}_{\operatorname{Aut}P}(N)$ on $P/N$. An independent
count takes a minimal generating tuple $(t_i)$ of $P$ and tries every
tuple $y_i\in Nt_i$. It tests whether the assignment $t_i\mapsto y_i$
respects a presentation of $P$ and generates $P$. More precisely, it
expresses the presentation generators as words in the $t_i$, tests the
relators on the resulting words in the $y_i$, and checks that the
original $t_i$ then map back to the proposed $y_i$. Generation is
automatic for $N\le\Phi(P)$ by the Frattini property; otherwise it is
checked by subgroup order. Each successful tuple defines exactly one
automorphism over $Q$ and every such automorphism occurs once. The
exact ratio frequencies (ratio : count) from this second test are

| Source order | Frequencies |
|---:|:---|
| 32 | 2:17 |
| 64 | 2:140, 4:221, 8:50, 24:12 |
| 243 | 3:49, 6:12 |
| 729 | 3:379, 6:180, 9:932, 18:66, 27:354, 54:189, 432:36 |

These give (1) without any logarithmic rounding.

**Section defect.** Use left conjugation
$\alpha_x(n)=s(x)ns(x)^{-1}$ and $[q,x]=qxq^{-1}x^{-1}$. Applying
(4) to $s(x)n=\alpha_x(n)s(x)$ shows that multiplicativity requires
$\alpha_{qxq^{-1}}=\alpha_x$ for every $x$. This also suffices, by the
semidirect product multiplication law. Thus

$$
\psi_q\text{ is an endomorphism}
\quad\Longleftrightarrow\quad
\alpha([q,x])=1\quad\text{for all }x\in Q. \tag{8}
$$

Since all commutators together generate $Q'$, a nontrivial action of
$Q'$ forces failure for some $q$. In (2) surjectivity gives
$\alpha(Q')=(\operatorname{Aut}D_8)'\cong C_2$. Indeed $B_j$ has
generators $a,b$ with $|a|=8$, $bab^{-1}=a^u$, $b^2=a^v$, where
$(u,v)=(-1,0),(3,0),(-1,4)$ respectively. Thus
$B_j'=\langle a^{u-1}\rangle=\langle a^2\rangle$ and
$Z(B_j)=\langle a^4\rangle$, since no element outside $\langle a\rangle$
commutes with $a$. The central quotient is $D_8$. A normal subgroup
of order two is central, so the surjections are precisely
the identifications of that quotient with $\operatorname{Aut}D_8$.
Modulo target conjugation there are $|\operatorname{Out}D_8|=2$
choices, and `IdGroup` on both products gives (2).

For an algebraic check of (3), write
$N=\langle r,t\mid r^4=t^2=1,\ trt=r^{-1}\rangle$.
Its automorphisms are generated by $\sigma:(r,t)\mapsto(r,rt)$
and $\tau:(r,t)\mapsto(r^{-1},t)$, since the images of $r,t$ must
be $r^{\pm1},r^it$. Restriction $R\to\operatorname{Aut}N$ has kernel
$\operatorname{Hom}(Q,Z(N))$: an automorphism fixing $N$ pointwise
sends $s(x)$ to $d(x)s(x)$ with $d(x)$ central in $N$ by compatibility
with conjugation, and $Q$ fixes $Z(N)\cong C_2$ pointwise. Hence $d$
is a homomorphism and conversely each such $d$ works. The kernel has
order four since each $B_j$ has abelianization $C_2^2$.

Restriction hits $\tau=c_t|_N$ by conjugating in $P$. Write
$\alpha_x=\sigma^{i(x)}\tau^{e(x)}$ with $e(x)\in\{0,1\}$. Then
$d(x)=r^{e(x)}$ satisfies $d(xy)=d(x)\alpha_x(d(y))$, since $e$ adds
modulo two and $\alpha_x$ acts on $r$ by the sign $(-1)^{e(x)}$.
Also $[\sigma,\alpha_x]=\sigma^{2e(x)}=c_{d(x)}|_N$. These two
identities make $ns(x)\mapsto\sigma(n)d(x)s(x)$ a homomorphism,
bijective on each coset and over $Q$. Restriction therefore hits
$\sigma$ too, proving $|R|=4\cdot8$.

**Split census.** For each base and kernel, `AllHomomorphismClasses(Q,A)`
with $A=\operatorname{Aut}N$ lists representatives modulo conjugation
in the full target. Keep precisely those with `Size(Image(h,DerivedSubgroup(Q)))>1`.
Conjugating an action by $b\in A$ just changes kernel coordinates by
$b$, inducing an isomorphism over $Q$ and preserving $\rho$. Thus this
tests every indicated action. GAP's right-action convention amounts
to using conjugation by the inverse section element; the derived
image and the conjugacy-class count are unchanged.

For each `SemidirectProduct(Q,h,N)` the second embedding marks the
kernel; transport it along the isomorphism to a pc group. Starting
with `AutomorphismGroup(P)`, take successive setwise stabilizers of
the cosets $Nt_i$ for generators $t_i$ of $P$. The intersection is
exactly $R$: fixing these cosets gives $\pi f=\pi$ on generators and
hence everywhere, and the converse is immediate. Divide its order by
$|N|$ and tabulate by base. This gives (5) and (6).

## Computational checks

GAP 4.16.1, with each script run inside the installed Cygwin shell as

```
timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g file.g < /dev/null
```

The following scripts are in this directory; revision logs have the
same names with `Lnc3_` replaced by `Lnc3_rev_` and extension `.out`.
All six reruns matched their original outputs line for line, including
`SCREEN PASS` and the three empty `noninc` lists in the action censuses.

* `Lnc3_ver1_d.g` splits (1) by quotient class. `Lnc3_s1_screen.g`
  independently counts the lifts for (1) and checks the total 2,637.
  Its additional split-action samples are **not** used for (5)–(6).
* `Lnc3_ver1_a.g` checks (2)–(3) on all six classes, both by coset
  stabilizers and by filtering all automorphisms of a permutation copy.
* `Lnc3_ver1_c1.g` and `Lnc3_ver1_c2.g` use kernel indices 1–7 and
  8–14 at order 16. Adding their frequencies (183 and 327 classes)
  gives (5). `Lnc3_ver1_c3.g` uses all five kernel indices at order
  27 and gives (6). These use `Lnc3_ver1_clib.g` and
  `Lnc3_ver1_common.g`. All automorphism checks load `screenlib.g`
  and run `ScreenSelfTest()`; the class-only count needs no automorphisms.

The original `Lnc3_check1.g` and `Lnc3_check3.g` also compare the
orders directly for (1). Their `LogInt` gains are floors, not exact
logarithms in general. The original 320 and 16 cases of
`Lnc3_check6.g` and `Lnc3_check7.g` are script-dependent samples:
`GQuotients(Q,H)` identifies maps modulo all automorphisms of $H$,
not just those induced by its normalizer in $A$, and distinct Sylow
subgroup classes can fuse in $A$. The complete tables supersede them.

## Relevance

The [class-two argument](../g21/Lnp2_gen.md) uses a section lifting
$Z(Q)$ centrally. When $Q'\le Z(Q)$ this kills the derived action,
so (8) holds for every $q$. In (2) even killing $Z(Q)$ in the action
does not suffice. The failure concerns the displayed section and
construction, not all possible sections. By (7), any periodic orbit
must find its non-increasing edge outside the stated families. The
tables do not exclude these covers as increasing steps of a larger
orbit, or settle MathOverflow 27861.

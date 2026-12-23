# Ltc2 — The small-gain frontier of the twisted binary graph

## Claim

Take finite $2$-groups $P$ and finite nontrivial abelian $2$-groups $A$.
Write $F_A(P)=\operatorname{Hom}(A,Z(P))\rtimes\operatorname{Aut}P$
for postcomposition, and call $g_A(P)=|F_A(P)|/|P|$ the gain (the
additive gain is its base-two logarithm). Require $\operatorname{Aut}P$
to be a $2$-group, equivalently $F_A(P)$ to be one. Write $b:i$ for
`SmallGroup(b,i)` in GAP 4.16.1.

**Small-gain theorem (computer assisted).** For $|P|\le512$, the table
lists *every* source of gain at most two for at least one of the three
twists. Entries larger than two are included to expose the other gains.
In each of the last two rows, read the centre-order formula separately
at each listed order. All centres in this table are cyclic.

| Source $P$ | $\lvert Z(P)\rvert$ | $\lvert\operatorname{Aut}P\rvert$ | $C_2$ | $C_4$ | $C_2^2$ |
|---|---:|---:|---:|---:|---:|
| $1$ | 1 | 1 | 1 | 1 | 1 |
| $C_2$ | 2 | 1 | 1 | 1 | 2 |
| $C_{2^n}$, $2\le n\le9$ | $\lvert P\rvert$ | $\lvert P\rvert/2$ | 1 | 2 | 2 |
| $8:3=D_8$, $16:8$ | 2 | $\lvert P\rvert$ | 2 | 2 | 4 |
| $16:6,\ 32:17,\ 64:51,\ 128:160,\ 256:538,\ 512:2041$ | $\lvert P\rvert/4$ | $\lvert P\rvert$ | 2 | 4 | 4 |
| $32:11,\ 64:31,\ 128:133,\ 256:502,\ 512:2014$ | $\lvert P\rvert/8$ | $\lvert P\rvert$ | 2 | 4 | 4 |

Thus there are 23, 12, 10 admissible sources, respectively, including
the trivial group. The only non-increasing edges are ties: the ten
cyclic sources (including $1$) for $C_2$, $1,C_2$ for $C_4$, and $1$
for $C_2^2$. Of the **15 nonabelian source/twist pairs**, exactly the
two with source $D_8$ have a binary second successor. They share the
initial order sequence
$$
8,\quad16,\quad256,\quad65536,\quad 2^{42}.
$$

**Incoming form.** For arbitrary $A$ as above, the simultaneous
conditions $|F_A(P)|\le1024$ and $g_A(P)\le2$ have the following
classification, **without bounding the source order**:

* $P=1$; or $P=C_{2^n}$ with $n\ge1$, where, writing
  $A=\prod_j C_{2^{b_j}}$, one has $s=\sum_j\min(n,b_j)\le2$ and
  $n+s\le11$;
* $P=8:3$ or $16:8$ with any cyclic $A$;
* one of the last two rows with $A=C_2$.

In particular any nonabelian source of a non-increasing edge must
have **target order greater than 1024**, even off an orbit. More
sharply, if a binary successor has order at most 1024 and has a
nonabelian source with noncyclic centre, then the gain is at least
four. If $P$ is nonabelian, $|F_A(P)|\le1024$, and *both* successors
are $2$-groups, the gain is at least four **unless** $P=D_8$ up to
isomorphism and $A$ is cyclic. Four is attained with $P=D_{16}$,
$A=C_2$ (subscripts denote orders).
These are local tests, not inferences from the known $2^{22}$
bound on periodic orbits.

## Proof

Decomposing $A$ as above gives
$$
|\operatorname{Hom}(A,Z)|=\prod_j |Z[2^{b_j}]|,\qquad
Z[t]=\{z\in Z:z^t=1\}.
$$
Consequently $C_2$ minimizes gain, and $|F_A(P)|\ge2^r|\operatorname{Aut}P|$
for $r=d(Z(P))$, the number of cyclic factors of the centre; $d$ denotes
minimum generator number throughout. For
cyclic $P\ne1$, the gain is $2^{s-1}$; $F_A(1)=1$. A noncyclic abelian
$P$ has $|\operatorname{Aut}P|\ge|P|$ by [O2 §2, preliminaries](../g10/O2_gen.md)
and $r\ge2$. For class exactly two the lemma in that same section gives
$|\operatorname{Aut}P|>|P|$ except for $D_8$ and
$$
\langle x,y\mid x^{2^{a+1}}=y^2=1,\ y^{-1}xy=x^{1+2^a}\rangle,
\qquad a\ge2,
$$
where equality holds. Thus no class-two group of order $\ge1024$
is relevant to the incoming form, and exactly one class-two group of
order 512 qualifies for $C_2$. The direct check below identifies it as
$512:2041$. The scan through 256 uses no class restriction.

### Quotients instead of ten million automorphism groups

For the remaining cases set $Z=Z(P)$, $I=P/Z$, $C=Z(I)$,
$W=I/I'$, $2^m=|I|$, $J=|I:C|$, $h=|\operatorname{Hom}(W,Z)|$,
$B=\operatorname{Aut}P$. Now $I$ is nonabelian, $J\ge4$ and $d(W)\ge2$.
Identify $I$ with the inner subgroup of $B$. The shifts
$x\mapsto x f(xZ)$ for $f:I\to Z$ are automorphisms (invert by
negating $f$). They are exactly the kernel on both $I$ and $Z$, since
for any automorphism fixing both markings the central displacement
is multiplicative and kills $Z$. Their intersection with the inner
subgroup is $C$. Hence
$$
C\hookrightarrow\operatorname{Hom}(W,Z),\qquad
|B|\ge Jh\ge 4\cdot 2^{2r}.                                      \tag{1}
$$
For the target bound use $|B|\le L=1024/2^r$. Thus $r\le2$,
and by Gaschütz's theorem (W. Gaschütz, *Nichtabelsche p-Gruppen
besitzen äußere p-Automorphismen*, J. Algebra **4** (1966), 1–2)
the nontrivial outer group gives $m\le8$ for $r=1$ and
$m\le7$ for $r=2$. For order 512 alone we can just take $2\le m\le8$
and every abelian $Z$ of order $2^{9-m}$, using (1) and $L$; the
class-two cases with abelian $I$ are disposed of above.

Let $K$ be the Schur multiplier of $I$, and
$q=|\operatorname{Aut}I|\,|\operatorname{Aut}Z|$. A map $K\to Z$ is
called good if for every involution of $C$ some commutator of its
lift with a lifted generator of $I$ has nontrivial image under the
map. Compute commutators in a Schur cover. Write $R$ for the number
of good maps. The other necessary tests are
$$
\exp K\ge\exp C,\qquad
q\le L R < L|\operatorname{Hom}(K,Z)|.                         \tag{2}
$$
Here and below an involution has order **exactly** two.

For completeness, the marked-extension calculation proving (2) and
used to resolve its survivors is as follows; see also
[P5 §§1–2](../g16/P5_gen.md) and [O7 §3](../g14/O7_gen.md).
Choose lifts of cyclic-basis generators of $W$ (orders $d_j$);
they generate $I$ by the Burnside basis theorem. Present $I=F/N$
on them, $F$ free. The relation group $N/[F,N]$ has torsion
$(N\cap F')/[F,N]\simeq K$ by the
[Hopf formula, Brown–Ellis Theorem 1 at $n=1$](https://groupoids.org.uk/pdffiles/brown-ellis.pdf),
with quotient the
free lattice having basis $d_j e_j$ in $F^{ab}$. The torsion is
identified with the Schur-cover kernel by lifting the generators:
they generate the cover since the central kernel lies in its derived
subgroup, so the torsion maps onto that kernel, of the same order.
Thus commutators over central elements are computed there; their
coordinates are independent of the lift. A lift of an element of $C$
of order $\exp C$ defines a commutator homomorphism into $K$, of
that same order if a good map exists: a smaller order would give a
nonidentity involution power commuting with all lifts. This proves
the exponent test.

A marked central extension by $Z$ is specified by a homomorphism
$N/[F,N]\to Z$, modulo the changes of generator lifts by central
elements. Indeed pushing out the free central extension
$F/[F,N]\to I$ along this homomorphism constructs it; conversely
choosing lifts in the extension gives that map and recovers the
extension by surjectivity and equality of orders after pushout.
Changes leave the $K$ part alone and change the lattice coordinates
by $d_j Z$. Thus above each map $K\to Z$ there are
$\prod_j|Z/d_j Z|=h$ marked classes. The prescribed kernel is the
*full* centre exactly for good maps, since any excess centre has
nontrivial image in $C$ containing an involution. The zero map fails.
Changing the two markings acts on these $hR$ classes; its orbits are
the abstract isomorphism types since the full centre is characteristic.
The stabilizer consists of the pairs induced by automorphisms; its
kernel upstairs has size $h$ by (1). Thus on an orbit of length $\ell$
$$
|\operatorname{Aut}P|=hq/\ell.                                \tag{3}
$$
Since $\ell\le hR$, this proves (2).

The computation first checks the cheaper strict right-hand bound in
(2), then $R$ by evaluating the commutator coordinates for all
multiplier maps. `SchurExtensionEpimorphism` on the polycyclic
presentation uses the torsion subgroup of its central kernel for
these coordinates (the multiplier in the free central extension).
For the finite implementation of (3), take
$e=\max(\exp Z,\exp K)$, and in the product of the Schur cover with
$\prod C_{ed_j}$ use the subgroup generated by the lifted generators
paired with the corresponding cyclic generators. Its kernel over $I$
is $K\times\prod C_e$: the torsion maps onto $K$ with zero cyclic
coordinates, and the lattice maps onto the remaining coordinates.
This realizes the relation group modulo $e$ times that group: the
map factors through this quotient and both have order $|K|e^{d(W)}$.
All maps to $Z$ factor through it. Lifts of generators of
$\operatorname{Aut}I$ act on the relation rows by precomposition,
and generators of $\operatorname{Aut}Z$ on the columns by
postcomposition, reducing the lattice rows modulo $d_j Z$. This is
`P5Cover`/`P5Orbits`; direct tests check the permutation actions,
the mass $hR$, and the surviving group's order, quotient and full
automorphism order. No `IdGroup` at 512 is used.

### Why the incoming search has no hidden source cutoff

Only orders $\ge1024$ remain. Write $Z=C_{2^j}$ or
$Z=C_{2^j}\times C_{2^b}$ with $j\ge b\ge1$. For the cyclic case
$|\operatorname{Aut}Z|=2^{j-1}$, while for rank two
$|\operatorname{Aut}Z|\ge2^{j+3b-2}$. For $j>b$ the latter is equality:
both diagonal entries must be odd and each off-diagonal map has $2^b$
choices, using invertibility modulo two. For $j=b$ there are
$6\cdot2^{4(b-1)}$ choices by lifting the six invertible binary matrices.
Since $|\operatorname{Hom}(K,Z)|\le|K|^r$, (2) gives finite loops:
$$
\begin{array}{ll}
10-m\le j\le\log_2(L|K|)-\lfloor\log_2|\operatorname{Aut}I|\rfloor+1
  & (r=1),\\
j+b\ge10-m,\quad j+3b\le
\log_2(L|K|^2)-\lfloor\log_2|\operatorname{Aut}I|\rfloor+2
  & (r=2).
\end{array}
$$
The deliberately rounded bounds include all possibilities. For rank one
the preliminary test uses $C\hookrightarrow W$ (as abstract abelian
groups, since the cyclic-target Hom factors have orders $\gcd(d_i,2^j)$)
and the smallest permitted $j$ in (1), where $h$ is smallest.

When $m=8$ the outer group has order two. By
[G1(D)3](../g18/G1_rev.md), for $U=P/P'$ and $E=2^j$ one has
$ZP'/P'\le U^E$. If $\exp W<E$, then $\exp U<E$: otherwise
$U/U^E$, a quotient of $W$, has exponent $E$. Hence $Z\le P'$.
In this case the multiplier maps onto $Z$ (the derived group is the
image of $F'$ in the marked extension), so $\exp K\ge E$ is necessary.
This is the only extra cyclic-centre pruning rule.

### Second edge

Here is an order-independent way to check the surviving nonabelian
cases. For $P$ of cyclic centre under $C_2$ put $B=\operatorname{Aut}P$,
$W_0=Z(B)[2]$, and $Y=F_{C_2}(P)=C_2\times B$ (the unique nontrivial
central involution is fixed). If $W_0\not\le\Phi(B)$ then some
binary character splits off a $C_2$ from $B$: choose an involution
outside the Frattini subgroup, and a character nontrivial on it.
Thus $Y$ has $C_2^2$ as a direct factor, giving an order-three
automorphism by cyclically permuting the three nonzero vectors.
The next twisted group is not binary.

Otherwise let $u$ generate the displayed $C_2$. Every automorphism
of $Y$ sends $u$ to $uw$ with $w\in W_0$, since it must remain a
central involution outside $\Phi(Y)=1\times\Phi(B)$. Every choice
occurs via a shear fixing $B$. An automorphism fixing $u$ induces an
arbitrary automorphism of $B=Y/\langle u\rangle$, with the remaining
component an arbitrary character $B\to C_2$; conversely these block
maps are invertible. Consequently
$$
|F_{C_2}^2(P)|=2^{1+d(B)}|W_0|^2|\operatorname{Aut}B|.          \tag{4}
$$
Here the extra factor $2|W_0|$ is $|Z(Y)[2]|$.
The direct checks below give the split case for all the listed
nonabelian groups except $D_8$, and give the nonsplit case for $D_8$
and $D_{16}$. For $8:3$ and $16:8$ the centre of $Y$ has exponent two,
so **every cyclic twist** gives identical first and second operations:
evaluate the homomorphisms at a generator. On the binary $D_8$ tail
all input centres through order $65536$ have exponent two as well.
All gains between binary groups are powers of two. Thus the table
and (4) give the stated sharp alternative.

## Computational checks

GAP 4.16.1 with SmallGrp, AutPGrp and polycyclic, in this directory;
each run used `timeout -s KILL 900 /opt/gap-4.16.1/gap -q -b -o 8g SCRIPT.g < /dev/null`.
The proof is relative to the SmallGroups classification and GAP algorithms,
as in [P7, computational checks](../g17/P7_gen.md), in particular
`polycyclic/gap/pcpgrp/schur.gi` for the free central extension.
The 10,494,213 groups of order 512 are covered by a quotient sieve,
**not** by calling `AutomorphismGroup` ten million times. The sieve
requires no isomorphism identifier at 512.

* [Ltc2_check.g](Ltc2_check.g) reads the complete cached automorphism
  orders from `../../search/out/ag_<n>_*.txt` produced by
  [autgraph.g](../../search/autgraph.g). It checks dense, unique index
  coverage and positive corrected orders, handling `cyc` by the unit
  formula. Through 256 it filters binary automorphism orders at most
  the input order, which is necessary since the Hom factor has at
  least two elements for nontrivial inputs; it recomputes those
  automorphism orders and the three gains. For the 512 extensions
  it never requires the *quotient's* automorphism group to be binary;
  it tests the actual source's order (3).
* The [default log](Ltc2_check.out) supplies the completed rows
  $m=1,\ldots,7$ and the order-256 quotient prefix ending **before**
  the checkpoint `AT 8 12000` (the default worker was stopped after
  that checkpoint; ignore its overlap). The range options
  `LTC_LO=12000 LTC_HI=28000` and `LTC_LO=28001 LTC_HI=56092`
  give [b](Ltc2_check_b.out) and [c](Ltc2_check_c.out). These are
  inclusive, and the covering intervals have sizes 11999, 16001,
  28092. For $m=8$ the numbers after (1) are 7821, 10329, 281, and
  after the cheap multiplier bounds 562, 180, 0.
* [Ltc2_check_large.g](Ltc2_check_large.g) handles rank two above
  512, with [output](Ltc2_check_large.out).
  [Ltc2_check_cyclic.g](Ltc2_check_cyclic.g) handles rank one above
  512: `LTC_BIG=1` for [smaller quotients](Ltc2_check_cyclow.out),
  then `LTC_LO` and `LTC_HI` for the three inclusive ranges
  [1–11500](Ltc2_check_cyca.out), [11501–24000](Ltc2_check_cycb.out),
  [24001–56092](Ltc2_check_cycc.out). The optional default
  [weaker run](Ltc2_check_cyclic.out) at bound 256 is not needed.
* [Ltc2_check_orbits.g](Ltc2_check_orbits.g) calls the P5 orbit
  implementation with [the P8 pc-cover method](../g18/P8_check_pc.g).
  Use `LTC_H=7` for [the low indices](Ltc2_check_orbits.out) and
  `LTC_M=8 LTC_HI=7999` for [the next part](Ltc2_check_orbits_a.out).
  [Ltc2_check_finish.g](Ltc2_check_finish.g) handles the rest of
  the order-512 cases and the unbounded rank-two cases, and checks the
  actual identifiers by isomorphism and the class-two control
  ([output](Ltc2_check_finish.out)). [Ltc2_check_ext.g](Ltc2_check_ext.g)
  handles the remaining cyclic-centre rows ([output](Ltc2_check_ext.out)).
  [Ltc2_check_audit.g](Ltc2_check_audit.g) joins the exact tests to
  all the raw survivors with no duplicate or missing keys, checks
  the rejection inequalities, and totals the marked masses
  ([output](Ltc2_check_audit.out)).

In the following table, `raw` counts quotient/centre pairs after the
cheap bounds, `class 2` uses O2 instead of orbit enumeration, `lift`
counts pairs passing the exact $R$ test and requiring orbits. The
last columns concern **only** those lifted pairs. The first seven
rows have source order 512.

| $m$ or extra search | raw | class 2 | lift | marked | types | minimum Aut order |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 2 | 0 | 0 | 0 | — |
| 3 | 3 | 1 | 2 | 52 | 17 | 512 |
| 4 | 9 | 2 | 6 | 5692 | 305 | 1024 |
| 5 | 20 | 1 | 8 | 2024 | 160 | 1024 |
| 6 | 87 | 0 | 17 | 1848 | 221 | 1024 |
| 7 | 531 | 0 | 51 | 11328 | 1093 | 1024 |
| 8 | 742 | 0 | 50 | 5480 | 554 | 1024 |
| above 512, rank two | 5 | 0 | 4 | 5952 | 342 | 2048 |
| above 512, rank one | 272 | 0 | 17 | 2612 | 311 | 1024 |

The 1671 raw keys were matched exactly once. For the large-source
part, the rank-one raw counts by $m=3,\ldots,8$ are
$1,2,6,39,197,27$, the last split $19+8+0$; the rank-two counts
by $m=3,\ldots,7$ are $0,3,2,0,0$. In particular no source of
order at least 1024 and class at least three survives the target cap.
The only qualifying class-at-least-three orbit at order 512 has $I=8:3$,
$Z=C_{64}$, pc code `42628919786003208806482609451168760830`.
`IsomorphismGroups` matches it to $512:2014$. The direct checks at
indices 2014, 2041 give classes 3, 2 and centres $C_{64},C_{128}$
respectively, with 512 automorphisms each. The displayed gain formula
now gives every table entry. In the two nonabelian rows with centre
order greater than two, the Hom count can equal two only for $A=C_2$;
with centre order two it equals two precisely for cyclic $A$.

### Actual successors

[Ltc2_check_iter.g](Ltc2_check_iter.g) and its
[output](Ltc2_check_iter.out) cover all 45 source/twist pairs. At
each binary step they use `Image(IsomorphismPcGroup(AutomorphismGroup(P)))`
as complement and the product of the $Z(P)[2^{b_j}]$ as module,
transporting the restricted action of each automorphism along the
isomorphism. The code checks the order of each built semidirect
product. Nonbinary targets and targets above the input cap $2^{15}$
are counted by the exact order formula before constructing them.

* Five pairs are fixed ($1$ for all three twists, $C_2$ for both
  cyclic twists). Thirty leave the binary class at the second step;
  six more, $C_{2^n}$ under $C_4$ for $4\le n\le9$, at the third.
* The remaining four traces are the two $D_8$ cases and $C_4,C_8$
  under $C_4$. The latter start at the next step with $D_8$ and
  $D_8\times C_2$: reduction of odd units modulo four acts by
  inversion, with kernel trivial or split of order two respectively.
  [Ltc2_check_deep.g](Ltc2_check_deep.g) extends the common tail
  ([output](Ltc2_check_deep.out)). The successive input centres have
  elementary ranks $1,2,2,3$ and the automorphism orders are
  $8,64,16384,2^{39}$. We stop at the resulting order $2^{42}$,
  not claiming that growth alone precludes return.
* [Ltc2_check_split.g](Ltc2_check_split.g) independently tests the
  direct-factor criterion and (4) using `AutSucc`
  ([output](Ltc2_check_split.out)). For the sharp comparison $16:7=D_{16}$
  the actual twisted orders under $C_2$ are $16,64,4096$.

## Relevance

This tests the low-gain **arrows**, not just possible periodic vertices.
For instance $512:2014$ has an ordinary equal-order edge, but its
smallest twisted gain is two and the very next target has order
100663296, divisible by three. A construction searching backward from
a binary target of order at most 1024, with one more binary step and
a nonabelian source, can search only sources of at most one quarter
the target order, plus the stated $D_8$ exception. This does not close
`L_twist`.

Lean-ready local impossibility statement, using
`MO27861Skel.Direct.Next` from `lean/Skeleton.lean` (type signature,
not a claimed Lean verification):

```lean
open MO27861Skel.Direct in
example (A P : Type) [CommGroup A] [Group P] [Finite A] [Finite P]
    [Nontrivial A] (ha : IsPGroup 2 A) (hp : IsPGroup 2 P)
    (hn : ∃ x y : P, x * y ≠ y * x)
    (h₁ : IsPGroup 2 (Next A P)) (h₂ : IsPGroup 2 (Next A (Next A P)))
    (hs : Nat.card (Next A P) ≤ 1024)
    (hg : Nat.card (Next A P) < 4 * Nat.card P)
    (hx : IsEmpty (P ≃* DihedralGroup 4) ∨ ¬ IsCyclic A) : False := by
  sorry
```

The one-step version drops `h₂` and `hx`, replacing `hg` by
`Nat.card (Next A P) ≤ Nat.card P`. The proofs above are mathematical
and computer-assisted; GAP enumeration is not kernel verification.

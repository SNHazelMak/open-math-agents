# H1 — character indicators and the two index-four kernels

I use Case 2: $D=M\cap N$, $P/D=C_4\times V$, $V=C_2^2$, $N/D=C_4$, $M/D=V$. Write $G_v$ for the preimage of $C_4\times\langle v\rangle$ for $v\ne0$. The profile FS of a group is the multiset of irreducible complex character degrees, cyclotomic conductors and the entire sequence of $2^k$-indicators up to its exponent, starting at $k=1$. Beyond the exponent the indicator equals the degree.

**Outcome: partial NO progress; no WITNESS and no full disproof.** The strongest result using only the proposed overgroup profile is the abelian-maximal theorem below. The larger reductions use actual overgroup isomorphisms. In particular there is a finite reduction at each fixed bound on the number of distinct character degrees, and a rigid residual configuration for a gap at degree four. The proofs here are mathematical arguments, not Lean formalizations or independently refereed results.

**CONJECTURED (still open).** For nonabelian isomorphic kernels and equal overgroup abelianizations, the three overgroup FS profiles cannot all coincide. Replacing actual kernel isomorphism by kernel FS equality is **false**. The order-1024 certificate below is not a counterexample to the original conjecture.

## PROVED — index-two formula and a warning about the conductor

Put $a_{v,k}(\chi)=|N|^{-1}\sum_{g\in G_v\setminus N}\chi(g^{2^k})$ for $\chi\in\operatorname{Irr}(N)$. A fixed character has two extensions (an intertwiner for an outside lift can be rescaled over $\mathbb C$ to implement its square by Schur's lemma; the two signs give the extensions). They have indicator $(\nu_{2^k}(\chi)+a_{v,k}(\chi))/2$. A two-element orbit gives one irreducible induction by Frobenius reciprocity, with degree doubled and indicator $\nu_{2^k}(\chi)+a_{v,k}(\chi)$, since every even power is in $N$ and conjugation permutes both summation domains. Squared degrees account for $|G_v|$. At $k=1$, $a_{v,1}=0$ unless $\chi^v=\bar\chi$: for fixed $\chi$ this follows from the ordinary Frobenius–Schur theorem for the extensions; for a nonfixed character the induced character has to be self-dual to have nonzero indicator. Both signs have the same conductor, but this conductor is not determined by the conductor of $\chi$ alone (a sign character of $C_2$ extends differently across $C_4$ versus $C_2^2$).

## PROVED — a common probability space, including the projective obstruction

Write $Q_X=X/D$ for $X=M,N,G_v$, let $\rho\in\operatorname{Irr}(D)$, and set $d=\rho(1)$. Let $B\le Q_X$ be the inertia subgroup modulo $D$. Choose intertwining operators for the inertia group extending the representation of $D$ on each coset. Products of these lifts differ from the lift of the product by scalars, giving a factor set on $B$ (Schur's lemma). Let $R$ be the radical of the alternating bicharacter obtained by dividing the factor set by its transpose. For these abelian quotients every irreducible above $\rho$ has degree

$$d_X=d[Q_X:B]\sqrt{|B:R|}.$$

Indeed the multiplicity space of $\rho$ carries the inverse factor set; the irreducibles over the orbit are induced from these inertia-group representations, since restriction to $D$ is the direct sum of conjugate isotypic spaces permuted transitively. The twisted complex group algebra has basis indexed by $B$; its center has basis indexed by $R$ by commutation with the basis units. It is semisimple by averaging projections under conjugation by these units. It is free of rank $|B:R|$ over its center by taking coset representatives. Thus each of the $|R|$ simple blocks has dimension $|B:R|$. This proves the formula and the count. For cyclic inertia $R=B$; for Klein inertia either $R=B$ or $R=1$.

For $k\ge2$, **all** $2^k$-powers land in $D$. Consequently the normalized indicator is

$$b_{X,k}(\rho)=\frac1{|X|d}\sum_{x\in X}\rho(x^{2^k})$$

for every irreducible above $\rho$: use its restriction to $D$ and conjugate the sum. This holds at $k=1$ too for $X=M$. The mass of the orbit under $d^2/|D|$ equals $|R|d_X^2/|X|$. Hence the joint law of $(d_X,b_{X,2},b_{X,3},\ldots)$ under **one fixed** Plancherel distribution on $\operatorname{Irr}(D)$ is the corresponding normalized-character law for $X$. In particular matching FS forces the two kernel laws and separately the three overgroup laws to coincide. It does not require equality at each $\rho$.

## COMPUTED — controls

Run `.\run.ps1 ..\gen1\probe.g` from this directory. `probe.log`: the numbers of distinct (abelianizations, degree multisets, FS multisets) for SG(128,696), the equal-involution order-2048 example, g9_A1, g9_B1 and g8_A0 respectively are (1,2,2), (2,1,2), (1,1,2), (1,1,3), (1,2,3). In particular the equal-involution example does not pass the abelianization filter.

`.\run.ps1 sweep.g` (`sweep.log`) uses every parent of order 16,32,64,128 and all 3,200 order-256 parents in the PAIR files after verifying coverage of the parent range. It uses the evaluator's quotient enumeration and counts marked pairs, not parents. With $MN=P$, $N$ nonabelian, isomorphic kernels and equal overgroup abelianizations, there are respectively 0,0,0,212,1084 markings. All eligible actions are faithful (each direction has derived size larger than $|N'|$). Of these 208 and 744 respectively have equal character degrees; 64 and 128 even have equal degree-conductor distributions. **None** have all three root profiles equal. Thus no added separation over root counts was needed here. The nonisomorphic FS-matched kernel variant gave no further markings on these same parent lists; the PAIR list is not exhaustive for that variant.

## DEAD_END (counterexample proved and computed) — replacing the kernel isomorphism by its FS profile

`cand_h1weak.g` defines `Candidate()` of order 1024. In coordinates over $\mathbb F_2$, take central $W=(p,q,r,s)$ of dimension four and $P/W=(x,y,u,a,b,c)$ of dimension six. Specify squares by the quadratic map

$$Q=(xy+c(x+y+u)+au,\quad u+ax,\quad b(x+y)+cu,\quad a).$$

This is a group of order $2^{10}$: write $Q(v)=B(v,v)$ by choosing one orientation of each mixed monomial and diagonal entries for the linear terms; add $B(v,v')$ to the central coordinate of the product. Bilinearity gives associativity. Take $N$ on $x,y,u,a$ with all of $W$, and $M$ on $x,y,u,b,c$ with $p,q,r$. In the given presentation no commutator has an $s$-component, and $a^2=s$; hence the quotients and $MN=P$ are as required.

Here is an independent finite certificate for FS equality. For any indicated subgroup with vector dimension $m$ and designated central elementary abelian subgroup $W_0$, list for each linear functional $\ell$ on $W_0$ the half-rank $j$ of the polar form of $\ell Q$, and the sign $\epsilon$ (possibly zero) of $\sum_v(-1)^{\ell Q(v)}$. This produces $2^{m-2j}$ characters of degree $2^j$ by the twisted-algebra argument above (now over $W_0$); each has ordinary indicator $\epsilon$ by summing squares, since that sum is zero or $\pm2^{m-j}$ by squaring the sum and summing over differences in the radical. The conductor is 1 if real, 4 otherwise: all values belong to $\mathbb Q(i)$, and the ordinary indicator detects real-valuedness. The fourth indicator is the degree. The frequency rows below are ordered by $(j,\epsilon)=(0,+),(0,0),(1,+),(1,0),(2,-),(2,+),(2,0)$.

| subgroup | $m$ | frequencies of central functionals |
|---|---:|---|
| $M$ | 5 | 1,1,0,2,1,3,0 |
| $N$ | 4 | 2,2,0,4,2,6,0 |
| each $G_v$ | 5 | 1,1,1,3,2,4,4 |

Use `python quadratic.py 3` for the search, `.\run.ps1 weak.g` for direct GAP verification (`weak.log`); the evaluator gave 10, as its rank cap precludes testing $d(P)=6$. The kernels SG(256,27221) and SG(256,27041) differ already in center orders 8 versus 16: on $M$ the joint polar radical is trivial, and likewise on $N$, with designated centers of dimensions three and four. All three overgroups are pairwise **non**isomorphic. The example thus refutes the stronger profile conjecture, not the original H1. It shows neither the first degree of imbalance nor conductor refinement always breaks the cancellation between different $D$-characters.

## PROVED — descent by maximal subgroups with many linear characters

The degree-one multiplicities on **maximal subgroups**, rather than the FS tuples of the groups alone, allow a different index-two descent. This uses actual isomorphisms. Put

$$f=|N'|,\qquad r=\min_{[N:L]=2}|L'|.$$

**Theorem.** In Case 2, if $f>8r^4$ then a witness gives a witness of **half** the order, with kernel derived order $r$. Consequently a smallest witness has $f\le8r^4$. In particular, using just the elementary impossibility for abelian kernels, no witness with $f\ge16$ has a kernel with an abelian subgroup of index two. More generally a descent into any already excluded range of kernel derived orders is impossible. This is not a bound on the rank or exponent of $N'$ and does not require either action branch.

Here are the details.

1. If $X=BC$, with $B,C$ normal, $T=B\cap C$, $B/T$ cyclic of order two and $C/T$ abelian of order $k$, then $|X'|\le k|B'||C'|$. Modulo $B'C'$ both factors are abelian, $T$ becomes central, and the remaining derived group is the image of commutation with a single lift of the generator of $B/T$ on $C/T$. If instead $C/T$ is cyclic and $B/T$ elementary abelian of order four, interchange the factors: the bound with factor four holds for arbitrary cyclic order. In particular two distinct maximals $B,C$ give $|X'|\le2|B'||C'|$.
2. Thus $L$ minimizing $|L'|$ is characteristic in $N$, and the corresponding $A$ is characteristic in $M$, with $A\cong L$. Both are normal in $P$. If $D\le L$, then $|D'|\le r$ and $D\le A$: otherwise apply step 1 to $M=AD$ with $A/(A\cap D)=V$, $D/(A\cap D)=C_2$, obtaining $f\le4r^2$. The converse uses $N=LD$ with $L/(L\cap D)=C_4$. If neither contains $D$, then $A\cap D=L\cap D$, since otherwise $|D'|\le2r^2$ by the two-maximal bound in $D$, and $N=LD$ gives $f\le4r^3$. Therefore in both cases $T=A\cap D=L\cap D=A\cap L$.
3. If $D\not\le L$, set $E=AL$, of index two in $P$. We have $E\cap M=A$, $E\cap N=L$, and $E$ surjects onto both original quotients. Each $E_v=E\cap G_v=L(A\cap G_v)$ has $|E_v'|\le2r^2$, by step 1 with cyclic factors of orders four and two (commutator order at most two). Each is the **unique** maximal of $G_v$ with derived order at most $2r^2$, since two would imply $f\le |G_v'|\le 8r^4$. Hence all $E_v$ are isomorphic. This gives the claimed witness $(E,A,L)$.
4. If $D\le L$, then $L/D$ is the subgroup of order two in $N/D$ and $A/D$ is a direction $y$. Set $E_y=AL$. This is maximal in $G_y$ with derived order at most $2r^2$. The same uniqueness and the overgroup isomorphisms give isomorphic characteristic maximals $E_v$ on all lines. They are normal in $P$ since $G_v$ is normal. None equals $N$ by the bound on its derived order; $E_v\cap N=L$ since it is maximal in $N$ with derived order at most $2r^2$, and a different such maximal would give $f\le4r^3$ by comparison with $L$.
5. Now $P/L=C_2^3$ and the $E_v/L$ are three lines over the three distinct directions of $V$. If independent, $P$ is generated by the $E_v$. In the quotient by the normal product $\prod_v E_v'$, the image of $L$ is then central. As $N/L$ is cyclic this kills $N'$, giving

   $$ f\le\left|\prod_v E_v'\right|\le (2r^2)^3/r^2=8r^4 $$

   because all three factors contain $L'$. Thus the three lines span a plane. Its preimage $E$ satisfies $E\cap N=L$, $E\cap G_v=E_v$ and contains $A$. If $M\le E$ then $M\cap G_v$ would be three distinct maximals in $M$ of derived order at most $2r^2$, again impossible. Hence $E\cap M=A$, $E/A\cong C_4$, $E/L\cong V$ and the required overgroups are the $E_v$.

Step 3 preserves Case 2. Step 5 gives **Case 1** ($A\cap L=D$ has index eight in $E$), so in fact that branch is impossible. In Case 1 the minimum-order argument applies with no restriction on the kernels: outside their product an element of minimum order squares into the Klein-quotient kernel outside the intersection; kernel counts then give this smaller order on the other side of the product, so equal overgroup counts give it outside the product, impossible.

For completeness, in Case 2 with abelian kernels, $D$ is central. Let $n$ be the least order in $N\setminus D$; its roots of order dividing $n$ project onto the order-two subgroup of $N/D$ (an element over a generator would square to a smaller one outside $D$). By isomorphism the $n$-torsion of $M$ projects to a single line. Write $tD$ for a generator of $N/D$. Every $u\in M$ has $u^2\in D$, so $[t,u]^2=[t,u^2]=1$ as $P'\le D$ is central. Hence $t^2$ and the chosen order-$n$ element $s\in t^2D$ are central in $P$. An $n$-th root cannot have odd $t$-coordinate, since its square would have smaller order outside $D$ in $N$. All even roots are obtained by multiplying the roots in $M$ by $1$ or $s$. Thus the roots outside $N$ are confined to one direction, contradicting equal counts.

## PROVED — H1 itself for kernels with an abelian maximal subgroup and $|N'|\ge16$

**Theorem.** Suppose $MN=P$, $M\cong N$, $N$ has an abelian maximal subgroup and $f=|N'|\ge16$. Then the three overgroups cannot have both equal character degree multisets and equal element-order profiles. In particular H1 is true on this entire family, **without** assuming overgroup isomorphisms or applying the previous descent to the overgroups. Indeed equal FS would give both data: for the root count use the regular-character identity $\#\{g:g^n=1\}=\sum_\chi \chi(1)\nu_n(\chi)$.

By steps 1–2 of the preceding proof, $A,L$ are unique abelian maximals of $M,N$ respectively, characteristic in them, normal in $P$ and isomorphic, and $T=A\cap D=L\cap D=A\cap L$. Write $[x,y]=x^{-1}x^y$. Both $A,L$ centralize $T$, so $AL$ has class at most two and $[A,L]$ has exponent dividing two (use $A^2\le T$). An isomorphism $M\to N$ carries $A$ to $L$ and intertwines conjugation on these abelian groups by **any** choices of lifts outside them. For an abelian normal subgroup $B$ of index two, a lift $g\notin B$ and $n=2k$, write

$$Q_g(x)=(x^g x)^k\quad (x\in B).$$

This is a homomorphism and $(gx)^n=g^n Q_g(x)$ since $g^2\in B$. The images $Q_g(A)$ and $Q_h(L)$ for the two kernels have equal orders.

### I. $D\not\le L$ (root counts alone suffice)

Here $D/T=C_2$, $A/T=V$, $L/T=C_4$. Fix $d\in D\setminus T$. In $P/T$ the three indicated factors commute and give a direct product (all pairwise commutators lie in $T$ by normality, and $AL\cap D=T$). Put $n=2k$ equal to the least order outside $T$ in $L$. Its $n$-torsion projects exactly to the subgroup of order two in $L/T$ (square a generator lift). Choose $s\in L[n]\setminus T$. The $n$-torsion of $A$ projects to exactly one line $y$ in $V$, by equality of torsion counts after subtracting $T$. Also $s$ centralizes $A$, since $s\in L^2 T$. Thus $Y=A\langle s\rangle$ is abelian, $d$ normalizes it and $d^2\in T$. Any $n$-th root in $P$ has even $L/T$ coordinate, since the square of an odd one belongs to $L\setminus T$. Therefore all roots lie in $Y$ or $dY$. The roots in $Y$ outside $N$ occur on $y$ alone, since $s^n=1$.

The equation on $dY$ is $Q_d(x)=d^{-n}$ on $Y$. Its solution set, when nonempty, is an affine coset of a subgroup. Its projection to $V$ has equal nonzero fiber sizes on its support. Equal overgroup counts force both other directions to be present and $y$ absent, hence zero absent as well. It follows that $dL$ has no roots (odd $L/T$ coordinates were excluded). The isomorphism of kernels then shows that $dA$ has none either.

Thus on each of the two other lines there is an $a_i\in A$ projecting to that line such that $Q_d(a_i)Q_d(s)=d^{-n}$. Since $a_1,a_2$ generate $A$ modulo $T$, the image $Q_d(A)/Q_d(T)$ is cyclic of order at most two. So is $Q_d(L)/Q_d(T)$ by the order identity. But $s\in L^2 T$, so $Q_d(s)\in Q_d(T)$. This gives a root in $dA$, a contradiction.

### II. $D\le L$ (the Clifford orbit step)

Now $T=D$, $A/D$ is one line $y$ and $L/D$ is the order-two subgroup of $N/D$. Fix $t\in N$ generating $N/D$, and let $F=N'=[L,t]=[D,t]$; indeed $L=D\langle t^2\rangle$, and $L$ is abelian. For $u\in M\setminus D$ the quotient $G_{uD}/L$ is Klein, generated by the images of $t,u$. Its degree-four irreducibles are precisely the inductions from free orbits on $\widehat L$: inertia of order two is cyclic and full inertia gives degree at most two by the twisted-algebra formula. Put

$$g=|[L,u]|,\quad h=|[L,ut]|,\quad j=|[L,G_{uD}]|.$$

By inclusion-exclusion the proportion of free characters is

$$1-\frac1f-\frac1g-\frac1h+\frac2j.$$

Indeed fixing a character means annihilating the indicated commutator image, and any two fixed sets intersect in the common fixed set. On the line $y$, $u$ centralizes $D$ and $[L,u]\le F$ has order at most two. To see containment, put $c=[u,t]\in D$. Then $c^2=[u^2,t]\in F$ since $u$ centralizes $D$, and $[u,t^2]=cc^t\in F$. Thus $h=j=f$ and the proportion is zero or one half.

For either other direction, take a lift $w\in M\setminus A$. Then $|[A,w]|=|M'|=f$ and $[A:D]=2$, so $g\ge f/2$. The same proportion must occur. If $h\ge4$ then $1/f+1/g+1/h\le7/16<1/2$, impossible. If $h=1$, $w$ and $t$ act identically on $L$, since $t^2$ centralizes it. If $h=2$ the proportion is positive, hence one half, so $1/f+1/g=2/j$ implies $f=g=j$ as $j\ge f,g$. In either case

$$[L,w]\le F,\qquad |[L,wt]|\le2.$$

Let $n=2k$ be the least order in $N\setminus D$. As before choose $s\in L[n]\setminus D$. There is $b\in A[n]\setminus D$ by $A\cong L$. All $n$-th roots in $M$ belong to $A$, since all such roots in $N$ belong to $L$. No root in $P$ can have odd $t$-coordinate. The existence of $b$ and the overgroup counts therefore give roots $w s d_1$ and $w b s d_2$ with $d_i\in D$ and $w$ a fixed lift of one other direction.

If $n=2$, for **each** $u\in M\setminus A$ we have $u^2\in F D^2$ by taking the root in its direction, since $[L,u]\le F$ and $L^2=D^2$. Also $A^2=D^2$, as $b,s$ are involutions. Thus $\Phi(M)\le FD^2$ whereas $\Phi(N)$ contains $FD^2$ and $t^2\notin D$, impossible.

If $n\ge4$, $Q_w=Q_t$ on $L$ because the two actions differ by an image of order at most two and $k$ is even. On $AL$ the same expression $Q_w$ is multiplicative: $x^wx\in D$ for $x\in AL$ by the quotient $P/D$, $D$ is central in $AL$, and reordering factors incurs only commutators of order at most two killed by $k$. Also $w^2\in D$, so $(wx)^n=w^n Q_w(x)$. Comparing the two roots yields $Q_w(b)\in Q_w(D)$; thus $Q_w(A)=Q_w(D)=Q_t(D)$. Equality of image orders from the kernel isomorphism forces $Q_t(L)=Q_t(D)$. In particular $Q_w(s)\in Q_w(D)$, giving a root in $wD$, impossible. This proves the theorem.

## COMPUTED — independent checks and scope

`checks.g` (`checks.log`) tests the actual class fusion, restriction multiplicities, normalized indicator formula (including the involution vanishing implication), the two-maximal bound and some aligned intersections. It samples the first eligible marked pair of up to nine parents per order, and checks the maximal-pair bound in all parents through 64 and 270 evenly spaced parents per order 128–512. The order sequence in the table is 16,32,64,128,256,512.

| test | counts |
|---|---|
| marked parents (no isomorphism requirement) | 1,9,9,9,9,9 |
| $D$ or $N$ constituent comparisons | 17,306,612,1008,1836,2223 |
| nonunit restriction multiplicities | 0,15,44,78,148,65 |
| normalized indicators | 80,1594,2424,5600,10270,12046 |
| maximal subgroup pairs | 213,1656,15384,26949,78897,234489 |
| parents satisfying numerical gap $f>8r^4$ for themselves | 0,0,3,5,0,0 |

For the power sums **do not** use one representative per $X$-class before applying a single constituent of the restriction: that constituent need not be $X$-invariant. An initial diagnostic failed for precisely this reason; the corrected version sums over all elements grouped by their actual powers.

`axes.g` (`axes.log`) checks the two aligned positions on `cand_axis1.g` ($|P|=2048$) and `cand_axis2.g` ($|P|=1024$). Both have $f=16$, $n=2$; the counts of involutions outside $N$ on the three directions were (0,136,0) and (0,8,0). The containment example has no free orbit on any line. Both were scored 19 by the evaluator, which scores the ambient group over *all* markings: the summary about a small derived kernel is **not** the invariant of the marked pair used here. The degree-four free-orbit check ran on 158 abelian-normal/Klein pairs in total (53 positive free counts). The order-512 sample contributed none to that last test. No witness-only implication has been tested on a witness. All scores were obtained using unmodified local copies of `evolve\evaluate.ps1` and `evaluate.g` to contain the evaluator's scratch writes.

## PROVED — general degree and indicator kernel filtrations

For $d,e$ powers of two, write $R_{d,e}(X)$ for the intersection of kernels of complex irreducibles of degree at most $d$ satisfying $\nu_e(\chi)=\chi(1)$. Equivalently, their images have exponent dividing $e$: average the real parts of the traces of $e$-th powers of unitary matrices, each at most the degree, with equality only at the identity. Write $R_d$ when there is no exponent restriction. These are characteristic subgroups, and $R_1(X)=X'$ in the unrestricted notation. Unlike the FS tuple histogram, the filtration uses the actual characters.

For normal $Y\le X$ of index $q$ with $\exp(X/Y)=h$,

$$R_{qd,he}(X)\cap Y\ \le\ R_{d,e}(Y)\ \le\ R_{d,e}(X).$$

The right inclusion follows by restriction. For the left, induce each detecting representation of $Y$; the degree multiplies by $q$ and the exponent divides $he$ because restriction is a sum of conjugates and every $h$-th power belongs to $Y$. If $e\ge4$ and the quotient is one of our cyclic or Klein quotients, the intersection with $Y$ is redundant since quotient linear characters separate its elements. In the following statements one can replace every exponent parameter by unrestricted.

**No two consecutive flat steps.** For a smallest witness, for $X=N$ or $X=G_v$ and $e\ge4$,

$$R_{d,e}(X)\ne1\quad\Longrightarrow\quad R_{4d,4e}(X)<R_{d,e}(X).$$

Indeed write subscripts $0,1,2$ for $(d,e),(2d,2e),(4d,4e)$. Put $H_v=M\cap G_v$; $[M:H_v]=2$ and $[G_v:H_v]=4$. If $R_0(N)=R_2(N)$, the same holds for $M$. Then

$$R_1(N)\le R_1(G_v)\le R_0(N),\qquad R_2(M)\le R_1(H_v)\le R_1(G_v).$$

Sizes give equality of the two kernel subgroups and the three overgroup subgroups. If instead $R_0(G_v)=R_2(G_v)$, this holds on all lines. Use

$$R_0(N)\le R_0(G_v)=R_2(G_v)\le R_0(H_v)\le R_0(M).$$

In either case the common nontrivial subgroup is intrinsic in the kernels and in the overgroups, lies in $D$, and is normal in $P$. Dividing by it preserves the isomorphisms and the required quotients, contradicting minimality.

**A single flat step forces a free orbit (unrestricted $R_d$).** Still in a smallest witness:

* If $1\ne R_d(N)=R_{2d}(N)$, there must be a degree-$d$ irreducible of $D$ fixed by $N/D$ with a free $M/D$ orbit.
* If $1\ne R_d(G_v)=R_{2d}(G_v)$, there must be a degree-$d$ irreducible of $D$ extending to $M$ with a free $N/D$ orbit.

For the first assertion $R_{2d}(G_v)=R_d(N)$ by sandwiching, so $R_d(M)\ne R_d(N)$ or we have descent. Pick $x\in R_d(M)\setminus R_d(N)$, and an irreducible of $N$ of degree at most $d$ detecting $x$. Here $x\in D$ since both derived groups are in $D$. A constituent $\rho$ on $D$ detecting $x$ must have degree $d$, else inducing it to $M$ detects $x$ in degree at most $2d$ (irreducible degrees of a finite 2-group are powers of two, by successive index-two Clifford steps). Thus $\rho$ is the whole restriction. Its $M/D$ orbit must be free since otherwise the inertia formula gives degree at most $2d$ over it even with projective obstruction.

For the second assertion $R_d(G_v)=R_d(N)$ by sandwiching, so pick $x\in R_d(N)\setminus R_d(M)$. Choose a degree-at-most-$d$ irreducible of $M$ detecting it and a constituent $\rho$ on $D$ detecting it. If the $M/D$ orbit has size two, take the line fixing $\rho$; if it has size four take any line. In the first case $\rho$ extends across the fixing line and in the second induce it across that line. In both cases we obtain a character of $H_v$ of degree at most $d/2$ detecting $x$, which induces to $G_v$ in degree at most $2d$, a contradiction. The same applies for a fixed constituent of degree below $d$. Thus $\rho$ extends to $M$ and has degree $d$. If its cyclic orbit has size one, the alternating obstruction on $G_v/D=C_4\times C_2$ has radical of index at most four (the square of the order-four generator is in the radical). If its orbit has size two, the inertia in $P/D$ is $C_2\times V$. The commutator bicharacter on that inertia pairs the order-two cyclic direction with $V$ by a sign character, trivial on some nonzero line. For that $G_v$ the inertia obstruction vanishes. In both cases some $G_v$ has a character of degree at most $2d$ over $\rho$, impossible.

**Corollary (all witnesses).** Both $N$ and the $G_v$ have degree-two irreducibles. First note that any nontrivial action of $t$ of order dividing four on a finite abelian 2-group has an orbit of size two: if $t^2$ fixed exactly the same elements as $t$, the nonzero image of $t-1$ would have no nonzero element killed by $t+1$. Yet $t+1$ is nilpotent since $(t+1)^4$ maps into twice the group.

If $N$ had no degree two, the action on the dual of $D/D'$ would be trivial: a size-two orbit gives degree two by cyclic inertia. Thus $F=N'=D'=M'$ by orders. Then $F=R_2(N)\le R_2(G_v)\le R_1(N)=F$. Dividing by $F$ gives the impossible abelian-kernel configuration.

If all $G_v$ had no degree two, $R_1(G_v)=R_2(G_v)=F$ by sandwiching. If $F=M'$ again quotient by this common derived subgroup. Otherwise $t$ acts nontrivially on the dual of $D/M'$ since $N'=D'[D,t]$. A size-two orbit there is fixed pointwise by $M$. As above, the commutator pairing with the square direction has a nonzero kernel line in $V$; on this line we get a degree-two character of $G_v$, impossible.

## PROVED — a degree-four gap bounds the entire degree-two quotient

**Theorem.** In *any* witness, if $N$ has no irreducible of degree four, then

$$|N':R_2(N)|\le8.$$

This is a bound on a characteristic quotient, not an upper bound on $|N'|$. No assumption is made on higher degrees.

**A representation lemma.** If $X$ has no degree four and $|X':R_2(X)|>8$, the quotient $X/R_2(X)$ has a unique abelian maximal. Indeed, for any degree-two irreducible $\chi$ there is a nontrivial sign $\alpha$ with $\alpha\chi=\chi$. To see this, in the image of the two-dimensional representation take a nonscalar element central modulo scalars (the nontrivial projective image is a 2-group). Its two eigenlines are permuted, transitively by irreducibility, giving the sign and an intertwiner diagonal with entries $1,-1$. All linear self-twists are signs by determinants. In the conjugation representation $\chi\bar\chi$ each such linear character occurs once by Schur's lemma, so its sign stabilizer is either a line or a plane. In the line case the remaining summand has degree two and determinant $\alpha$, because the conjugation representation has determinant one.

For any two such characters $\chi,\psi$, the tensor product is reducible since its degree is four. Thus $\langle\chi\bar\chi,\psi\bar\psi\rangle>1$. A shared nonlinear summand forces the same sign by its determinant, so the sign stabilizers intersect nontrivially. A family of pairwise intersecting lines or planes over $\mathbb F_2$ either shares a line or lies in a single three-space: for two distinct planes take their three-dimensional sum; a third missing their common line has two distinct intersection lines in that sum, and no plane outside the sum can then meet all three. In the no-common-line case every stabilizer is a plane and all conjugation representations factor through at most three signs. Hence $X/R_2(X)$ has elementary abelian central quotient of rank at most three; its derived subgroup is generated by at most three central involutory commutators. In the common-line case the corresponding index-two kernel has abelian image in every degree-two representation: the intertwiner for the common sign has two distinct eigenvalues after rescaling its square to one (it is nonscalar). Thus the kernel is abelian modulo $R_2(X)$. Uniqueness follows from the two-maximal bound.

**Proof of the theorem.** Put $K=R_2(M)$, $J=R_2(N)$ and suppose $f_0=|N':J|=|M':K|>8$. Both $K,J\le D'$: induce each linear character of $D$ to each of the two kernels, using degree four and the assumed gap. Also $R_4(G_v)=J$ by sandwiching. If $K=J$, quotient by this subgroup (possibly trivial); the resulting witness has kernel with abelian maximal by the representation lemma and derived order $f_0\ge16$, already ruled out. Hence $K\ne J$, and neither equals $D'$.

Let $A/K$ and $L/J$ be the unique abelian maximals. Their preimages are normal in $P$ and neither contains $D$. Since $N=LD$ and $L/(D\cap L)\cong C_4$, the quotient $N'/D'$ is cyclic of order $h\le4$: modulo $D'$ both factors are abelian, the intersection central, and commutation with a lift of $D/(D\cap L)$ suffices. (In fact this gives $h\le2$ because that lift squares into the intersection.)

Now work modulo $K$, retaining the letters for subgroups. Put $T=A\cap D$; $T$ is abelian, $[D:T]=2$, and $N/T$ abelian of order eight (normal order-two subgroup with cyclic quotient). Some element of the original $J$ outside $K$ is detected by an irreducible of $N/K$; it must have degree at least eight by the gap. With abelian $T$ the inertia formula gives degree at most $\sqrt{8r}$ over an orbit of length $r$, so a free orbit on $\widehat T$ exists. No orbit can have length four: inertia of order two modulo $T$ is cyclic and would give degree four. A cyclic quotient of order eight is impossible: its generator squared would act with order four and have a size-two orbit by the nilpotence observation above, giving a size-four orbit under the generator. Thus $N/T=C_4\times C_2$, with generators lifting to $t,z$ where $z\in D\setminus T$ and $tD$ generates $N/D$.

Use additive notation for $T$ and denote the commuting actions by $\tau,\sigma$. Define

$$U=(\tau-1)T,\quad B=(\tau^2-1)T,\quad C=(\sigma-1)T=D'$$

in the quotient. Here $B\ne0$ by freeness. Every character not killing $B$ has orbit eight (its $\tau$-orbit has order four), hence is fixed by neither $\sigma$ nor $\sigma\tau^2$. Taking annihilators gives $B\le C$ and $B\le(\sigma\tau^2-1)T$. Each of $\tau^2,\sigma,\sigma\tau^2$ inverts $B$ because each is an involution inverting its difference image. Thus $B$ is elementary abelian.

On the dual of $T/B$ there are no free Klein orbits. Thus either one nontrivial direction acts trivially or each of the three fixed groups has index two. To justify this: three proper subgroups covering an abelian group are irredundant; every pair intersection equals the triple intersection (translate a point in the third alone), and modulo that intersection each subgroup has just one nonzero element (translate its nonzero elements by a fixed nonzero point of another). The direction $\tau$ or $\sigma\tau$ cannot act trivially there: for either operator $S$, $(S-1)T\le B$ would imply $B=(S+1)(S-1)T\le(S+1)B$, impossible by nilpotence.

If $\sigma$ is trivial modulo $B$, then $C=B$. The map $\tau+1$ surjects $U$ onto $B$, so $B/(\tau+1)B$ is an image of $U/B$, itself a subgroup of $N'/D'$ of order at most two. On elementary $B$, $(\tau+1)^2=0$, whence $|B|\le4$. If all three fixed groups have index two, the images of $\tau-1,\sigma-1$ modulo $B$ are distinct lines (otherwise their annihilators coincide). Their mixed product is zero by commutation, and they have the same kernel there since their sum also has rank one. Every $x$ with $(\sigma-1)x\in B$ thus has $(\tau-1)x\in B$, so $(\tau-1)(\sigma-1)x=0$ since $\sigma$ fixes $B$. As $B\le C$, this shows $\tau$ fixes $B$. Then $B=(\tau+1)U$ has order at most two, since $|U:B|=2$, and $|C|\le4$. Either way $f_0=h|C|\le8$, a contradiction.

### Sharpening: if the two degree-two radicals differ, they differ by one bit

**Proposition.** In a Case-2 marking with isomorphic kernels but no degree four in the kernels, set $K=R_2(M)$, $J=R_2(N)$ and $I=K\cap J$. If $K\ne J$ then

$$[K:I]=[J:I]=2,\qquad |N':J|\in\{4,8\},\qquad [N':D']\in\{2,4\}.$$

No overgroup isomorphism is used here. Thus $KJ/I$ is a central Klein four in $P/I$. In a **smallest witness** satisfying these hypotheses the two isomorphic radicals are either elementary abelian or nonabelian. In fact $R_4(G_v)=J$ gives descent through any nontrivial subgroup defined by the same characteristic rule in $K,J$. If $K,J$ are abelian, either $K[2]\le I$ and hence $K[2]=I[2]=J[2]$ by orders, or $K=I\times C_2$ with a complementary involution, whence $K^2=I^2=J^2$ by orders. The latter must be trivial.

**Proof.** The argument above shows $K,J\le D'$ and $c=|D':K|=|D':J|\ge2$. Write $h=|N':D'|$, $f_0=ch$. If $h=1$ and $D/K$ has central elementary abelian derived subgroup, a lift of the cyclic generator of $N/D$ acts trivially on the abelianization of $D/K$. It thus acts trivially on the derived subgroup (commutation is bilinear), and its square acts trivially on $D/K$. If in addition every character of $D/K$ has degree at most two, cyclic inertia and the gap imply every irreducible of $N/K$ has degree at most two, impossible since $J\not\le K$. This disposes of $f_0=2$: then $M/K$ has derived group of order two, and the representation lemma gives an abelian maximal or a central quotient of rank at most three. In the second case character degrees are at most two by $\chi(1)^2\le[X:Z(X)]$ (orthogonality), and the same bound on degrees passes to subgroups.

Suppose first $M/K$ has no abelian maximal. By the representation lemma its central quotient is elementary abelian of rank at most three, hence exactly three. The alternating commutator map on the exterior square is injective: otherwise a nonzero kernel vector, necessarily decomposable in dimension three, would give a commuting plane and an abelian maximal. Thus $f_0=8$. The projection of $D/K$ to this three-space is a plane or the full space, since it is nonabelian. Full projection would give $h=1$, just excluded. Therefore $c=2,h=4$, and $KJ=D'$ gives the assertion.

Otherwise $f_0>2$ gives uniqueness of the abelian maximals $A/K,L/J$. They cannot contain $D$ since $c>1$. The preceding proof applies up to and including the module calculation: none of that calculation required $f_0>8$, only $K\ne J$, $f_0>2$ and abelian maximals. In particular $h\le2$. Use its notation in $P/K$. We have

$$ B=JK/K.$$

Indeed every character above a $T$-character not killing $B$ has degree eight, and upon killing $B$ there are no more orbits of length eight. The degree bound $\sqrt{8r}$ and the degree-four gap then leave only degrees one and two, proving equality by separation of points by irreducibles. Also $U\not\le B$ by nilpotence as in the module argument. If $C>B$ that argument already gives $|B|=2$ and $U\not\le C$ (the two distinct image lines). If $C=B$, again $U\not\le C$. Hence $h=2$.

To sharpen the latter case, return to the original group and put $T'=D\cap L$ (the prime on $T'$ here is a label only). We have $J=[T',T']$, by the following two steps. First $R_2(L)=J$ by restriction and induction across index two and absence of degree four in $N$. As $[L,L]\le J$ this says $L$ has no degree two and $[L,L]=J$. Second $L/T'$ is cyclic of order four; any nontrivial action on the dual of $T'/[T',T']$ would have an orbit of size two and hence give degree two in $L$. Trivial action gives the required equality. In particular $T'\ne A\cap D$ since the latter has derived subgroup in $K$.

Modulo $K$, choose $z$ in $T'$ outside $T$, and $t\in L$ over a generator of $N/D$. Put $T_0=T\cap (T'/K)$. Then $(\sigma-1)T_0=B$ by the derived-subgroup identity, and $(\tau-1)T_0\le B$ since $[L,L]=J$. As $\sigma$ fixes $B$, commutation of the two operators gives $(\tau-1)B=0$. Now $(\tau+1)U=B$ with $|U:B|=2$ in the case $C=B$, so $|B|=2$. This proves the proposition.

**A size consequence, requiring minimality.** If $K\ne J$ and $K$ is nonabelian in a smallest witness lacking degree four in $N$, then

$$\dim_{\mathbb F_2} Z(I)[2]\ge6,\qquad |P|\ge 65536.$$

Indeed a central involution of $K$ outside $I$ would give $K=I\times C_2$, so $K'=I'=J'$ by orders, a nontrivial descent. Likewise for $J$. Hence $Z(K)[2], Z(J)[2]$ are precisely the two fixed subspaces of $K,J$ acting on $E=Z(I)[2]$. They have equal dimensions and cannot be equal, by the same intrinsic descent. Take a complete $P$-invariant flag in $E$: a finite 2-group has a nonzero fixed vector on any nonzero binary module, by counting orbits, and one iterates on quotients. On any section of the flag of dimension at most four the acting image has order at most $2^6$ by unitriangularity. All its irreducibles have degree at most four by the degree-square sum. Consequently both $K=R_4(M)$ and $J=R_4(N)$ act trivially on each such section (apply the same bound to each subgroup image). If $\dim E=5$, differences from the identity therefore map the last one-dimensional quotient to the first one-dimensional subspace, giving at most one nonzero difference map. Equal fixed-space dimensions would again force equal fixed spaces. This proves the dimension bound, so $|K|\ge128$. And $N/K$ has an irreducible of degree at least eight because $J\not\le K$ and there is no degree four, giving $|N/K|\ge128$ and the claimed bound.

There is also a strict one-step version of the degree filtration on the radicals themselves under these minimality hypotheses. If $1\ne R_d(K)=R_{2d}(K)$, the index-two sandwich implies $R_d(K)=R_d(I)$, and similarly for $J$ by isomorphism, giving descent. Thus all dyadic steps from $R_1(K)$ decrease until triviality.

### Sharpening with the overgroup isomorphisms: only one residual pattern

**Theorem.** Suppose $K\ne J$, the kernels lack degree four, the overgroups are isomorphic and $M'\ne N'$. Then necessarily

$$[M':K]=8,\quad[D':K]=4,\quad [M':D']=2,\quad G_v'=P'=M'N',\quad R_2(G_v)=KJ.$$

In particular the three groups $G_v/KJ$ are isomorphic. The extra hypothesis $M'\ne N'$ is the conclusion of the concurrent Aletheia r8 NO Theorem 18 under exactly the witness hypotheses. The proof below retains it explicitly, so no part of the calculation relies on the correctness of that external result.

First suppose $c=2$, so $D'=KJ$. We have $KJ\le R_2(G_v)$: $J$ is contained by restriction, and $K=R_4(M)\le R_2(M\cap G_v)\le R_2(G_v)$ by index-two induction and restriction. There is a direction $v_0$ with a lift $a_0\in M$ centralizing $D$ modulo $K$. Indeed, if $M/K$ has an abelian maximal $A/K$, then $A$ projects onto $V$, $T=A\cap D$ has index two in $D$, and fixing $z\in D\setminus T$ gives a surjective homomorphism

$$A/K\to M'/K,\quad aK\mapsto [a,z]K$$

with image of $T/K$ equal to $D'/K$. Since $h=2$, a nonzero line has image zero modulo $D'$, and adjusting its lift by $T$ gives the assertion. Otherwise the projection of $D/K$ to the central quotient of $M/K$ has codimension one as proved above, so some nonzero direction comes from the center.

Thus $(D\langle a_0\rangle)/KJ$ is an abelian maximal of $G_{v_0}/KJ$. All irreducibles of the latter have degree at most two, so $KJ=R_2(G_{v_0})$ and hence $KJ=R_2(G_v)$ on every line by isomorphism and inclusion. Consequently every $G_v/KJ$ has an abelian maximal. Choose a different direction $v$ with lift $a\in M$. The commutator images of $D$ with $a,t$ modulo $KJ=D'$ are respectively $M'/D'$ and $N'/D'$, both nontrivial and distinct: in the abelian-maximal case use the displayed map and take $a$ in $A$, and in the three-space case the images of $D$ and $a$ generate $M/K$ modulo its center. Since $G_v/D=C_4\times C_2$, an abelian maximal containing $D/KJ$ would require one of $a,t,at$ to centralize $D/KJ$, impossible. One not containing $D/KJ$ would require an index-two subgroup of $D/KJ$ centralizing both lifts. This is impossible for $h=4$ by the image sizes; for $h=2$ their two kernels are $T/KJ$ and $(D\cap L)/KJ$, distinct as proved above. This excludes $c=2$.

Hence $c=4$, $h=2$, and both abelian maximals exist. Here $T_0=A\cap L$ in the original group has index four in $D$ because $T=A\cap D$ and $D\cap L$ are distinct maximals. In particular $P=AL$. Work modulo $KJ$. Then $T_0$ is central since $A,L$ are abelian in this quotient; $[A,L]\le T_0$ by normality. Choose $z\in(D\cap L)\setminus T$, $e\in T\setminus L$, and $t\in L$ generating $N/D$. In additive notation on the central commutators let

$$p=[e,z],\qquad s=[e,t],\qquad r=[a,z],$$

where $a\in A$ lifts a line with nonzero image under the displayed map modulo $D'$. These form three independent involutions: $p$ generates $D'/KJ$, the latter two are independent modulo $D'$ since $M'\ne N'$, and $s^2=r^2=1$ by $e^2,z^2\in T_0$ in multiplicative notation. Again take $a_0$ centralizing $D$ modulo $K$. Then $G_{v_0}'$ modulo $KJ$ is generated by $p,s,q_0=[a_0,t]$. Here $2q_0$ belongs to $\langle p,s\rangle$ since $a_0^2\in D$. Each of the other two derived groups contains $\langle p,s,r\rangle$. Equal sizes force all three to be exactly this three-space (the commutator $[a_0,t]$ also belongs to the sum of the other two derived groups by bilinearity). These generate the full derived subgroup since $P=AL$ and commutation is bilinear modulo $KJ$, giving the first four assertions.

Finally the two subgroups of $G_{v_0}/KJ$ generated over $T_0$ by $(e,z,a_0,t^2)$ and $(e,t,a_0)$ have index two: the first omits the odd cyclic coordinate, the second omits $z$ (use $a_0^2\in T$, $t^4\in T_0$ from the order-eight quotient calculation). Their derived groups are respectively $\langle p\rangle$ and $\langle s,q_0\rangle$ and intersect trivially. Inducing their linear characters gives $R_2(G_{v_0}/KJ)=1$. As before this implies $R_2(G_v)=KJ$ on every line, proving the theorem.

### A further obstruction: incompatible rank-six and rank-four central extensions

**Proposition.** Under the hypotheses of the preceding theorem no kernel isomorphism preserves $I=K\cap J$. In particular $|K|\ge4$, $|N'|\ge32$, $|P|\ge2048$. Moreover $A/T_0=C_2^3$ whereas $L/T_0=C_4\times C_2$, and $L$ is characteristic in each $G_v$.

Continue in the original subgroups, with notation as above. The order-two groups $KJ/J$ and $KJ/K$ are central in the respective ambient quotients. Write $T_1=D\cap L$. Then $T_1/J$ is abelian normal of index eight in $M/J$. Also $M/T_1$ is abelian as $M=AD$, $A'\le K$, $D'\le KJ$ and $[D,M]\le T_1$ by normality of $T_1$ and $[D:T_1]=2$. Every linear character of $T_1/J$ nontrivial on $KJ/J$ has a free orbit: above it, degree is at least eight since $K=R_4(M)$, and at most $\sqrt{8r}$ for orbit size $r$. Consequently for every $b\in A\setminus T_0$ the image $[T_1,b]J/J$ contains $KJ/J$ (take annihilators). If $b$ centralizes $T_0$ modulo $J$, this image has order at most two and is generated by $[z,b]J$. Thus $b$ maps to the kernel of the commutator map with $z$ modulo $KJ$ on $A/T_0$. The kernel has order two and is generated by $a_0T_0$: the image is $\langle p,r\rangle$. In particular $e$ does not centralize $T_0$ modulo $J$. Since $[A,T_0]\le K$ maps into the central subgroup of order two in $P/J$, every square from $A$ centralizes $T_0$ modulo $J$. These squares belong to $T$, so must in fact belong to $T_0$. This proves $A/T_0=C_2^3$; the type of $L/T_0$ follows from $t^4\in T_0$ and $L/T_1=C_4$.

The center of $G_v/KJ$ is precisely $C/KJ$ with $C=T_0\langle t^2\rangle$. Indeed the four coordinates $e,z,t,b$ for a lift $b\in A$ of the line have trivial simultaneous commutator radical modulo $C$: commutation with $e$ forces the $z,t$ coefficients to vanish, then commutation with $z,t$ kills both remaining coefficients by independence of $p,s,r$ and $q_0\notin\langle p,s\rangle$. Thus $C$ is intrinsic on each line, as is $J=R_4(G_v)$. The centralizer of $C/J$ in $G_v/J$ contains $L/J$, and on each of the two nonexceptional lines it is exactly $L/J$: no nonidentity element of $(A\cap G_v)/T_0$ there centralizes even $T_0$ modulo $J$. Hence equality on all lines by isomorphism, also proving the characteristic assertion.

If $a_0$ centralizes $T_0$ modulo $J$, in $P/J$ the commutator $[a_0,t]\in T_0/J$ commutes with $a_0$ and $t$; its square is $[a_0^2,t]=1$ since $a_0^2\in T_0$ and $L/J$ is abelian. Then $a_0$ centralizes $C/J$, impossible. Thus the pairing from $A/T_0$ to the characters of $T_0/J$ by commutation into $KJ/J$ is injective.

Now $A/I$ has central derived group $K/I$ of order two, since the map to $P/J$ embeds this **derived group** in $KJ/J$. Its alternating commutator form has rank six: the abelian subgroup $T_0/I$ has index eight, and the three independent pairings above force rank at least six (equivalently the center is in $T_0/I$ and has index eight there). But $L/I$ has central derived group $J/I$ of order two, likewise detected in $P/K$. Its commutator form has rank at most four since the abelian subgroup $T_0\langle t^2\rangle/I$ has index four (squares are central). Rank two would give degree-two characters by inducing across an abelian maximal, impossible since $L$ has none. Hence the rank is four. Any kernel isomorphism maps $A$ to $L$ by the characteristic abelian maximals modulo the degree radicals; it cannot preserve $I$. This forces $I\ne1$, and $|P|\ge4\cdot128|K|$ as above.

If $|K|=4$, then $K,J$ must be elementary abelian and $K\le Z(M), J\le Z(N)$, even without minimality: cyclic radicals have a unique order-two subgroup, and if $[K,M]$ is nontrivial then $[K,M]=I=[J,N]$ since $KJ/I$ is central in $P/I$. Either would force kernel isomorphisms to preserve $I$.

Also $T_0$ cannot be abelian. For any isomorphism $\phi:M\to N$, the commutator form of $L/\phi(I)\cong A/I$ has rank six. If $[T_0,T_0]\le\phi(I)$ then $T_0\langle t^2\rangle$ would again give an abelian subgroup of index four there, impossible. Thus $[T_0,T_0]\le I$ but $[T_0,T_0]\not\le\phi(I)$.

### COMPUTED — path forms raise the order bound to 32768 in this residual pattern

Here is a small exhaustive calculation **on binary linear relations**, not a search of candidate groups. Continue with the preceding hypotheses, work modulo $KJ$, and write $Z_0=T_0/KJ$, $Z=C/KJ=Z_0\langle t^2\rangle$ in the original notation. Then $Z_0$ is central, and $Z$ is the common center of the three overgroups. Their central quotients are four-spaces. The three commutator labels $p,s,r$ are independent elements of order two even if some of them disappear modulo $2Z$.

In coordinates $(e,z,t,b)$ for a lift $b\in A$, the only potentially nonzero commutations are $[e,z]=p,[e,t]=s,[z,b]=r_b,[t,b]=q_b$, with $r_{a_0}=0$, $r_a=r_{aa_0}=r$. For a binary functional on $\langle p,s,r\rangle$ the polar form is nonsingular exactly when $p q_b+s r_b=1$, evaluating letters by the functional (expand the determinant, the square of this expression). The number of nonsingular forms is invariant under isomorphism, since the derived subgroup and center are intrinsic. It is two on the exceptional line. Thus if $q_a=\alpha s+\beta r+\gamma p$, we need $\gamma=\alpha\beta$: on $p=0$ the product $sr$ takes value one exactly once, and on $p=1$ one completes the product $(s+\beta)(r+\alpha)$. Replacing $a$ by $ae^\alpha$ and $t$ by $tz^\beta$ therefore arranges $q_a=0$, relabeling $s,r$ accordingly. Applying the same argument on the last line gives $q_0=r+\eta(s+p)$, $\eta\in\{0,1\}$.

The three forms now have only adjacent nonzero commutators along the paths

$$ (z,e,t,a_0),\qquad(t,e,z,a),\qquad(tz,e,z,aa_0e^\eta). $$

In each case the three edge labels form a basis. For each path record these labels and the four vertex squares modulo $2Z$. This is seven binary vectors in a common space. A change of path basis must preserve precisely the non-edge zero relations and have independent new edge labels. Its effect on the seven vectors is determined by bilinearity and $(xy)^2=x^2y^2[y,x]$. `pathforms.py` enumerates all 32 possible substitutions by testing ordered independent four-tuples, and compares the resulting linear relation spaces up to these substitutions. Early rejection by the two endpoint squares is valid: in these forms the endpoints are exactly the two nonzero vectors whose commutator map has rank one (or check the 32 substitutions).

For reproducibility the finite parameter cut is as follows. Set $\zeta=z^2$, $\epsilon=e^2$, $u=a_0^2$, $v=a^2$, $d=t^4$ in $Z_0/2Z_0$; the same letters will also denote their images in $Z/2Z$, where $d$ vanishes and $\theta=t^2$ supplies an independent coordinate outside the image of $Z_0$. Write $[\,\cdot\,]$ for binary span. In $Z_0/2Z_0$:

* Equality of overgroup abelianization types implies that $u,v$ are either **both in** $[p,s,r,\zeta,\epsilon,d]$ or **independent modulo** that span. Indeed their square groups contain the common squares of $N$ and all three commutators, and modulo these the extra vectors on the three lines are $u,v,u+v$. Both alternatives are tested.
* Since $KJ\le D'$, the kernel abelianizations are unchanged. Comparing their square groups gives

  $$|[p,r,\zeta,\epsilon,u,v]|=2|[p,s,\zeta,\epsilon,d]|.$$

  Similarly $A/M'\cong L/N'$ gives $|[p,r,\epsilon,u,v]|=2|[p,s,\zeta,d]|$. The factors two come from $\theta$.

In the first alternative the first size equality forces $r$ independent of $p,s,\zeta,\epsilon,d$ and $[p,r,\zeta,\epsilon,u,v]=[p,s,r,\zeta,\epsilon,d]$. Thus in $Z/2Z$ we may enumerate the first four vectors $p,s,\zeta,\epsilon$ up to basis change (each next vector is in the existing span or a new basis vector), fix $r$ as an additional independent vector, and try all $u,v$ in the joint span with the indicated equality. In the other alternative we enumerate $p,s,\zeta,\epsilon,r$ up to basis change and fix $u,v$ as two additional independent vectors. After the path equivalence check, lift back to $Z_0/2Z_0$ by either leaving $d=0$ or adjoining it as one new independent coordinate, with all possible $d$-components (the independent $r$ in the first case may be its own chosen lift). Test both size equalities above.

The three independent commutation functionals on $Z_0$ from $A/T_0$ modulo $J$ vanish on $\epsilon,u,v,d$: the first three are squares in the class-two group $A/J$ with central derived group of order two, and $[t^2,A]\le KJ$ so $[t^4,A]\le J$. Hence, in the lifted space, putting $m=[p,r,\zeta,\epsilon,u,v]$, we obtain the lower bound

$$|Z_0|\ \ge\ \max\{|m|,8|[\epsilon,u,v,d]|\}\cdot 8/|[p,s,r]|.$$

The last factor bounds $|2Z_0|$ from below by the kernel on the original independent commutator space. `python pathforms.py` (`pathforms.log`) leaves 26 of 13,056 first-alternative patterns and 23 of 748 second-alternative patterns before lifting. Of the 640 and 995 accepted lifts, respectively, all give lower bound at least 64. Therefore $|P|=64|KJ|\,|Z_0|\ge32768$ under the residual hypotheses. **These counts describe necessary linear conditions only**, not realizable groups; the survivors do not settle the gap case.

`path_unpruned.log` repeats the classification with the three endpoint rejection filters disabled; it obtains the same numbers. The order bound includes a computational step. To apply it to **all** witnesses omitting degree four in the kernels requires two external project theorems: $M'\ne N'$ (r8 NO Theorem 18), and kernel derived order at least 16 (r5–r6). Both apply to witnesses without a rank or action hypothesis. In fact, if $K=J$ then $R_4(G_v)=J$ makes $P/J$ a witness, yet the degree-four gap bound above gives its kernel derived order at most eight. Thus with those two inputs every witness of order less than 32768 needs degrees $1,2,4$ in both kernels. I have not re-proved the two external theorems here.

## PROVED — a global bound for a smallest witness in terms of abelian index

These deductions use the full isomorphism requirement rather than just FS. Here “smallest” may also mean smallest among witnesses with an abelian subgroup of index at most a prescribed bound: subgroups and quotients preserve that condition by intersection and image respectively.

**Power threshold.** Every proper set of $2^a$-th roots of unity in a smallest witness, $a\ge1$, fails to be a subgroup. In fact for any nontrivial proper normal subgroup $U$ such that $U\cap X$ is selected intrinsically in each of $X=M,N,G_v$ (one rule on the two kernels, one on the three overgroups), the following trichotomy is impossible. The images of $U$ in the two quotients have equal orders by the kernel isomorphism. If one, then $U$ is a common intrinsic quotient kernel. If two, the overgroup intersections do not have equal orders. If four, $U$ itself with its two kernel intersections is a smaller witness. The root set, when a subgroup, satisfies the hypotheses and contains involutions.

In particular $\exp P\le |P:Z(P)|$. Write $m=|P:Z(P)|$. The transfer to $Z(P)$ is the homomorphism $x\mapsto x^m$: for coset representatives $r_i$ write $r_i x=z_i r_{\sigma(i)}$ and multiply all $z_i$. Multiplication of two inputs permutes the second list, giving a homomorphism. On each permutation cycle of length $q$, the product of the corresponding factors is $r_i x^q r_i^{-1}=x^q$ since $x^q$ is central. Hence the $m$-th roots form a subgroup, which must be all of $P$ (the abelian case is excluded).

**Breadth growth.** Write $b_X(x)=\log_2[X:C_X(x)]$ and $U_a(X)=\langle x:b_X(x)\le a\rangle$. For $X=M,N,G_v$,

$$U_a(P)\cap X\ \le\ U_{4a}(X)\ \le\ U_{4a+2}(P)\cap X.$$

For the second inclusion an element's class size increases by at most $[P:X]$. For the first, write an element as a word in generators of breadth at most $a$, closed under inverses and conjugation. Some nonempty consecutive subword of length at most $[P:X]$ maps to the identity modulo $X$: use repeated prefix values, or the entire word if shorter. Move this block to the front by conjugating it by the preceding prefix and repeat after removing it. Each extracted block has breadth at most $4a$ by intersecting the factors' centralizers. This proves the inclusion. In a smallest witness,

$$U_a(P)<U_{4a+2}(P)\qquad\text{whenever } U_a(P)<P.$$

Indeed the subgroup contains $Z(P)\ne1$; equality would make all its intersections intrinsic as prohibited above.

**Finite-index consequence.** If a smallest witness has an abelian subgroup $B$ of index $2^k$ (not necessarily normal), put $a_0=k$, $a_{i+1}=4a_i+2$. Then $B\le U_k(P)$, so $U_{a_k}(P)=P$ by strict growth. At most $k$ elements of breadth at most $a_k$ suffice to generate $P$ together with $B$, by increasing the generated subgroup successively. In $B$, simultaneous centralization of these elements is exactly membership in $Z(P)\cap B$. Therefore

$$b=\log_2[P:Z(P)]\le k(1+a_k).$$

This bounds the **order**, not just the central index, although very coarsely. Choose at most $b$ lifts generating $H$ with $P=H Z(P)$. Then $|P'|\le2^{b(b-1)/2}$: by induction, choose a central subgroup of order two in $P/Z(P)$ with preimage $C$. The image of commutation with a lift of its generator is central of exponent at most two and order at most $2^{b-1}$ (it factors through $P/C$). Killing it makes $C$ central and permits induction with central index at most $2^{b-1}$. Thus $H\cap Z(P)$ has at most $s=b+b(b-1)/2$ generators, using its image in $H/H'$ and its intersection with $H'$.

Write $Z(P)$ as a product of homocyclic blocks of exponents $2^i$, $1\le i\le b$, by the power threshold. In each block switch basis to put the projection of $H\cap Z(P)$ in the first $s$ coordinates by elementary divisors. If more than three coordinates remain, the images of their basis elements in $P/D=C_4\times C_2^2$ have a generating sublist of at most three for the subgroup they generate (reduce modulo doubles). Subtracting a combination of this sublist from another basis vector gives a cyclic direct summand in $D$ with complementary central factor containing $H\cap Z(P)$. It splits off $P$ by adjoining $H$ to that complement. Cancelling it in the kernel and overgroup isomorphisms gives a smaller witness: cancellation holds for finite groups, since one may cancel the positive common factor in all homomorphism counts from finite groups, and induct on the source order by subtracting counts with each nontrivial kernel to recover injective counts. Thus

$$\log_2 |P|\le b+(s+3)b(b+1)/2.$$

The bound is far too large for a search. It reduces existence at any fixed upper bound on abelian index to finitely many ambient groups; it gives **no absolute bound** on that index.

### Combining the filtrations: a finite obstruction by number of distinct degrees

**Claim.** For any integer $l\ge1$ there is a computable $B(l)$ such that existence of a witness with at most $l$ distinct irreducible character degrees in $N$ implies existence of *some* witness of order $\le B(l)$. The latter need not retain the degree-count condition. The point is that a negative finite check to that bound would remove the entire degree-count range, not just kernels of bounded size.

1. Choose a smallest witness subject to the $l$ condition. The no-two-flat-steps proof uses only quotient descent, so remains valid: quotient degrees form a subset. In particular $R_{4^l}(N)=1$, since each nontrivial step $R_d(N)>R_{4d}(N)$ consumes a new degree in $(d,4d]$. Take the faithful sum of irreducibles of degree at most $r=4^l$. Every irreducible occurs in a tensor power: the matrix coefficients of the sum separate the finite set of group elements and their products are coefficients of tensor powers. By finite interpolation they span all functions (for each point multiply functions separating it from the other points after subtracting constants and rescaling). Orthogonality excludes any missing irreducible. Starting at degree one and tensoring by one summand at a time, the largest degree reachable in at most $j$ steps grows by a factor at most $r$ per strict increase. It increases strictly at most $l-1$ times. Thus $\max\chi_N(1)\le r^{l-1}$, and induction from $N$ gives the ambient bound $m=4r^{l-1}$.
2. Now minimize witness order subject to maximum ambient degree $\le m$, which is inherited by quotients and by subgroups (induce any irreducible from a subgroup and use reciprocity). The breadth argument still applies. Put $a=\lceil\log_2(2m^2)\rceil$. The average of $1/|x^P|$ is $|\operatorname{Irr}(P)|/|P|\ge1/m^2$ by the degree-square sum. Thus $S=\{x:b_P(x)\le a\}$ has density at least $1/(2m^2)$. The subgroup $U=\langle S\rangle$ has index at most $2^a$, and every element of $U$ is a word of length at most $6m^2$ in $S$: along a shortest path in its Cayley graph the closed one-neighborhoods at every third vertex are disjoint and each has size $|S|$. Every element of $U$ has breadth at most $6m^2a$. Iterating $z\mapsto4z+2$ from $a$ a total of $a$ times gives $u$ with $U_u(P)=P$. Since $U$ is normal, at most $a$ elements of breadth $\le u$ generate modulo $U$, and every coset has a representative of length at most $2^a$ in those generators and inverses. Thus all class sizes are at most $n=2^{6m^2a+2^a u}$.
3. For clarity, a direct bounded-class-size argument gives an explicit derived-order bound. Choose $x$ with maximum class size, and $y_i$ with $x^{y_i}$ listing that class. Put $W=\bigcap C_P(y_i)$ of index at most $n^n$. For $w\in W$ the conjugates $w x^{y_i}$ already exhaust $(wx)^P$ by maximality. Hence $[W,P]\le C=\langle[x,g]:g\in P\rangle$ (compare $w^g x^g=w x^{y_i}$). This $C$ is normal by the commutator identity. It is generated by at most $n$ elements, each of order at most $2^{\binom{2\log_2 n}{2}}$: apply the central-index bound for the derived order proved above to $\langle x,g\rangle$, where centralizing both generators costs index at most $n^2$. Similarly $[C:Z(C)]\le n^n$ by centralizing its generators; $P/C$ has central index at most $n^n$ because $W$ maps to its center. Applying that same bound to both groups and using the generator orders for $C/C'$ gives

   $$\log_2|P'|\le s_*:=n\binom{2\log_2 n}{2}+2\binom{n\log_2 n}{2}.$$

4. At most $s_*$ irreducibles are needed to separate $P'$: decrease the common kernel on $P'$ at every step, using faithfulness of the regular representation. Each irreducible representation of a finite 2-group is monomial. For a short proof, work in its image; in degree $>1$ choose a nonscalar element central modulo scalars, as in the representation lemma. Its eigenspaces form a transitive system permuted by the group. The stabilizer acts irreducibly on each chosen eigenspace (a proper invariant subspace would give a proper invariant sum of translates). Induct on dimension and transport a monomial basis along the orbit, giving a basis with matrices permuting the basis lines. Thus a subgroup of index at most $m!$ has abelian image. Intersect for the chosen irreducibles: the resulting subgroup is abelian since its commutators lie in their common kernel on $P'$. Use $k=\lceil s_*\log_2(m!)\rceil$ in the preceding abelian-index bound to get $B(l)$. In this last application no further minimization is needed since the two descents still preserve the ambient degree bound.

This is a conditional size reduction, **not** an argument that $l$ is bounded in an unknown witness.

## COMPUTED — additional checks, limitations, and reproduction

From this directory run `.\run.ps1 <name>.g` (GAP 4.16.1, default `timeout 450`) or `python <name>.py`. Each GAP batch below used selected SmallGroups at orders 16,32,64,128,256,512, **not** all parents. Each has a same-name `.log` with the completion marker. The evaluator library emits an unbound `Candidate` syntax warning when imported by the generic probes; the evaluation entry point is not called by those probes.

| Script | What was actually tested |
|---|---|
| `radical.g` | The restriction/induction inclusions and conditional equalities for the ordinary and exponent-restricted radicals: 18,108,108,108,108,108 chains. One free Klein-orbit implication triggered at 256; no nontrivial double plateau and no free cyclic-orbit implication triggered. |
| `degree4.g` | Pairwise self-twist intersections, small exceptional central quotient, unique abelian maximal when forced; 15,36,29,14,3,2 groups without degree four, counting the extra dihedral controls. Four instances without a common sign. |
| `modules.py` | Simultaneously unitriangular binary actions of the cyclic order-four and commuting involution operators in dimensions 3–5. Respectively 0,64,2624 pairs passed all input filters including the orbit and image-index conditions; all passed the image bounds. This does not test arbitrary abelian 2-groups. |
| `breadth.g` | Transfer, central index, generator rank, and 72,120,132,132,132,132 breadth inclusions. Four proper plateaux occurred at 512 in non-witnesses. |
| `finite.g` | Maximum-class commutator construction, degree mass, detection, and the degree-gap checks on maximals and cyclic quotients. Nontrivial commutator images in 9,17,18,19,19,19 groups; 68,79,77,55,4,1 no-four maximal checks. |
| `adjacent.g` | Isomorphic index-two pairs in sampled groups, testing the abelian square/torsion alternative and the two central fixed spaces, plus low-dimensional actions of $R_4$ on selected sections; 153,176,239,217,105,49 pairs, including extraspecial controls at orders 128 and 512. |

The full unequal-radical configuration already requires $|P|\ge1024$ from $|N/K|\ge128$ and $|K|\ge2$; the GAP samples cannot exercise it directly. The path calculation checks only the stated necessary linear implications. The three explicit controls `cand_h1weak.g`, `cand_axis1.g`, `cand_axis2.g` all define `Candidate()` and have saved `.eval` results from the local evaluator snapshot. None scores 100.

**Remaining gap.** No reason is known here for the number of degrees to be bounded, or for the two radical filtrations to admit an aligned quotient in every witness. In the degree-four-gap pattern even $I=K\cap J$ is provably **not** preserved by the kernel isomorphism. Quotienting blindly by that intersection, or identifying characters by their FS tuples alone, would invalidate the argument.

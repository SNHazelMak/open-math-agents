# H1 — character indicators and the two index-four kernels

I use Case 2: $D=M\cap N$, $P/D=C_4\times V$, $V=C_2^2$, $N/D=C_4$, $M/D=V$. Write $G_v$ for the preimage of $C_4\times\langle v\rangle$ for $v\ne0$. The profile FS of a group is the multiset of irreducible complex character degrees, cyclotomic conductors and the entire sequence of $2^k$-indicators up to its exponent, starting at $k=1$. Beyond the exponent the indicator equals the degree.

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

# Adversarial review — L4 `leaf_O2`

**Verdict: no_proof.** The draft explicitly leaves the leaf and every L3 residual row open. CD-I, the unweighted CD counts, the pointwise involution identity, and the conditional $n=1$ centre calculation are valid. The quotient maps and the attachment of hypotheses to rows need correction **before encoding**. No new closure or split follows.

## Mechanical screen first

- Reran `leaf_O2_cdi.g` in GAP. The counters accumulate across orders; the output at orders 8, 16, 32, 64 is respectively `(normal X, equal measure, bad)` = `(40,11,0)`, `(272,46,0)`, `(2054,262,0)`, `(20719,2320,0)`. Thus the order-64 contribution alone is `(18665,2058,0)`. The script tests (iv) on all normal subgroups, (i)–(iii) on equal-measure ones; it does not test the later O2 claims. Replacing `NormalSubgroups(P)` by `subs` through order 32 gave 3,236 subgroups cumulatively, 282 equal-measure, zero failures.
- I instrumented the two split `L2/leaf_O2_check.g` models in memory. For $q=2,4$ respectively, $(|P|,[M:D],[D:A],[F\cap D:A])$ was $(2048,4,1,1)$ and $(8192,4,2,2)$. Both had $H=K$, $Z(M)=C$, no involutions off $H$, and $B_i=F(B_i\cap M)$. The numbers of lines containing $B$ were 1 and 0. Exterior involution counts were $(96,96,96)$ and $(384,384,384)$. These are local controls, **not witnesses**: the derived orders of $M,N$ are 4 and 8.
- Independent pointwise count check: take $P=C_4\times C_2^2\times C_2^k$ with coordinates $(t,v,d)$, $N=\{v=0\}$ and quotient map $(t\bmod 2,\lambda(d)+\mu(v))$, $1\le k\le4$, all nonzero linear $\lambda$ and all linear $\mu$. All 416 bins in 104 configurations satisfied the identity and support condition. This tests the cover and quotient calculation, not CD optimality or minimality. Separately, on $Q=C_2^2$ the map $f(a,b)=(0,a)$ has image $Q_0=\ker f$ but $f(Q_0)=1$, directly exposing the map issue in §2.

## Inputs and scope

`Skeleton.lean` lines 2784–2792, 4344–4346 require a minimum witness with $MN=P$, $W\le D$, $H_M\not\le D$, ranks $(2,1)$, $H_P\not\le N$ and $H_PM<P$. These are not definitions of equal CD measure. The deductions in L2 §§1–2 are supported by `CONTEXT.md` Case 2, Lemma A, r2 Lemma 10 and c3 H5.5–6 (`cosci/c3/test1/report.md`). In particular:

- The three fixed spaces on $W$ have pairwise intersection $R$ of codimension two and codimension at most one individually, hence exactly one. Intersecting a commuting pair with $N$ and adjoining $W$ compensates each projection of order $1,2,4$ by at least the same gain in the opposite entry. This applies also to $G_i,N$ and $M,D$ since $W\le D$ centralizes $D$. Together with $M\simeq N$ it gives the common maxima, and monotonicity covers $N\cap K,K$ since they contain $D$.
- Extreme pairs then give $H\cap N=F$, $K_N=CW$, $B\cap D=A$, $K_D=K_MW$, and $K_N=K_iW$. The bottoms have common squares by the products with centralizing $W$, nesting and isomorphism; a nontrivial common square subgroup would descend. A moving lift in $H$ fixes $C$ and has rank one on $W$, so adjoining it to $F$ gives an optimizer on that line. Isomorphism gives the index two on every line, hence $HN=P$, $B_i=H\cap G_i$ and $[H:F]=[H:B]=4$. Also $F\not\le D$ (otherwise $F$ would optimize in $D$, contradicting $[F:A]=[B:A]>1$). As $H\le K$, this forces $HM=K$ and $[H\cap M:B]=2$.
- For $\alpha:M\to N$, $f(gF)=\alpha^{-1}(g)H$ has kernel $(\alpha(H\cap M))/F$ of order two. For $x\in(H\cap M)\setminus B$ the fixed subgroup of $x$ on $K_M$ contains $C$ and cannot have index at most two: otherwise $\langle B,x\rangle$ optimizes or beats the maximum in $M$. Hence it is $C$ and $\alpha(C)=K_N^\xi$ for $\xi=\alpha(x)F$. Moreover $K_i=C(W\cap K_i)$ by $C\le K_i\le CW$, with the extra factor central in $G_i=NB_i$. These are the required local transport facts.

No prohibited result is needed. In particular the order-8192 r12/r13 “O2” labels do not describe this leaf. The L3 fibre, nilpotency and nonzero-intersection corrections are respected in §0. The $e'=3$ condition there is necessary **in addition to**, not instead of, the proposed intersection equality.

## Proof audit

**§1.** CD-I is correct without normality. Equality of the weight bounds gives equality of centralizers; conversely containing both entries realizes the same weight. Centralizer reversal and $C_P(K_X)=H_X$ give the interval, and containing $H_P$ gives both extremes. The last equivalence follows by monotonicity and attainment. The extreme-pair facts used here follow from maximal commuting pairs being mutual centralizers and the join/meet product inequality in L2 §1.

**§1.1–1.2.** Both entries of each optimal pair lie in $H$. Testing containment of their product in $N$ or $G_i$ therefore gives exactly the zero or zero-plus-line counts, and isomorphism gives $e_1=e_2=e_3$. The full-plane term is necessary. Each bin is a union of $P$-orbits, since $H/F\simeq P/N$ is abelian. This gives a partition and counts weighted by orbit sizes, **not** an inference that the three numbers of $P$-orbits coincide: abstract isomorphisms of the $G_i$ have not been shown to preserve external fusion. The interval descriptions are valid. The identities $K_N=CW$ and $[K_M:C]=4$ use the replacement argument and the equal-weight index calculation respectively, not CD-I(ii) alone. Transfer elsewhere is conditional on equal measure.

**§2 (lines 118–122).** The printed $|D|=|M|/2$ is false: $M/D=P/N$ up to isomorphism, so $|D|=|M|/4$. The correct bookkeeping is

$$
[M:B]=[N:F]=|Q|,\qquad [D:A]=q|Q|/4,\qquad
[BD:D]=q,\qquad [F\cap D:A]=q/2 .
$$

Indeed $F\le N\cap K$ and $F\not\le D$, so $FD=N\cap K$ and $[F:F\cap D]=2$. Thus both listed $q$ cases have the right numerical conclusions. The natural map $P\to Q$ sends $D$ onto $Q_0$ because $DH=K$ (use $F\le H$ and $HN=P$, or $[D:F\cap D]=|Q|/2$). It sends $M$ onto $Q_0$ because $MH=K$. **Do not compose the first map with $f$**: that gives $f(Q_0)$, proper of index two whenever $\xi\in Q_0$. The arrow to $Q_0$ must mean restricting the codomain on $D$, not a surjection from all of $Q$.

**§3.** Intersecting each fibre in $P$ with the cover by the three $G_i$ counts the common $N$ fibre three times. This proves the identity. A non-even element generates $P/M$ modulo $M$, so its order is divisible by four; support and the $n=1$ conclusion follow. The twist for $G_i$ is valid because the CD tops are characteristic. But $\iota_M$ is undefined as written. The isomorphism $\alpha$ identifies $M/B$ with $N/F=Q$, **not** $Q_0$. If one counts $M$-involutions by their natural image $y\in Q_0$, the correct count is

$$
\sum_{s\in Q:\ f(s)=y}\iota_N(s).
$$

It is not an automatic twist on $Q_0$; the natural fibres have kernel $M\cap H>B$. The last sentence about R1.x is false: $q=2$ forces elementary $Q$, and R1.3 has $n\ge3$.

**§4.** When $n=1$, $H=K$ and $M\le H$. Thus $C\le Z(M)$, and $B<M$ forces $|M||Z(M)|<|B||K_M|=2|M||C|$. The index is a power of two, proving equality of the centres stated in the draft. With $q=2$ also $D=A$, $B$ projects onto one distinguished line and $M$ projects onto all of $H/F$, giving $B_i=F(B_i\cap M)$. The $S_2$ statement describes the stabilizer of a marked line in the abstract permutation group only; no such automorphism of the marked group has been established.

**§5.** The displayed noncontainment is correct. Write $J=[C,S]$. The rule $\sigma$ has value $J$ in $N,G_i$ because the extra factors of the bottoms are central there. Its value in $M$ contains $[C,f(S)]$ since the preimage in $M$ is $\alpha^{-1}$ of the corresponding preimage in $N$. But $|\sigma(M)|=|J|$, so containment of $J$ in $[C,f(S)]$ forces a common nonzero rule and contradicts `descent`. Equivalently $\alpha([C,f(S)])=[K_N^\xi,S]\le [K_N,S]=J$. This proves the order inequality too. **“Subsumes” is overstated**: for verbal $\chi$ this gives the first commutator of L3 T, not its iterates as stated, and L3 S admits normal $f$-stable subgroups identified by an extra rule, not necessarily characteristic in $Q$. Taking $\Omega_1$ and $Z$ alone does not recover those results.

**§§6–7.** The table's second row must drop $H=K$, $Z(M)=C$ and “no involutions off $H$” as consequences of §4. R1.2a/b have $n=2$, R1.3 has $n\ge3$, so in fact $H<K$ there. The $n=1$ results apply exactly to R1.1 and R3.1. Read the quotient images as corrected above. The common module data do prevent distinguishing the lines by those data alone; they do not preclude a common intrinsic subgroup and descent. No necessity of a nonabelian or extension-class attack has been proved.

One valid bound for the suggested counting attack: whenever $q=2$, label the line containing $B$ by 1. Then $\mathcal C(M)\subseteq\mathcal C(G_1)$ and $\mathcal C(M)\cap\mathcal C(N)=\mathcal C(D)$ by CD-I. Both $B_1,K_1$ lie outside this union since their pair includes $B_1$ which is neither in $N$ nor in $M$ (it contains $F\not\le D$). They are distinct since $K_1\le K_N\le N$ and $B_1\not\le N$. Hence $e\ge e_0-|\mathcal C(D)|+2$. This is only a lower bound; no opposing inequality or contradiction is supplied.

**Disposition:** keep `leaf_O2` open with the same ten L3 rows. No new sub-branch is closed or introduced.

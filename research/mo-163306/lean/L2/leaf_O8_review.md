# Adversarial review of `leaf_O8_draft.md`

**Verdict: `no_proof`.** The split is valid. Neither O8a (one rank-one line) nor O8b (two) is closed. The draft explicitly says this; it gives no contradiction for either case and no witness. Keep `leaf_O8` open.

## Mechanical screen

- Reran `o8_chain.g` with GAP 4.16.1. Cumulative counts at orders 32, 64 and 128 were 3, 7 and 13, with zero failures and only the index pair $(4,2)$. The two parser warnings about `GX` on line 21 did not prevent completion. Order 128 was sampled at multiples of 7. Intersections of element centralizers suffice for the maximum because every optimizing coordinate is a full centralizer. These are **local cyclic sections**, not tests of the complete O8 hypotheses.
- Independent binary-vector check: take $S=R\oplus\langle w,u,x\rangle$, $Tx=u$, $Tu=e$, $T(R+\langle w\rangle)=0$, with $z_1,z_2$ the first two basis vectors of $R$. Set $A_i(R+\langle u\rangle)=0$, $A_iw=z_i$; enumerate $A_ix\in W$ (commutation with $T$ forces this). Retain commuting square-zero differences with common kernel $U=R+\langle u\rangle$. For $A_3=A_1+A_2+A_1A_2$, counts by number of rank-one lines were:

  | $\dim R$ | $e$ | 0 | 1 | 2 | 3 |
  |---|---|---:|---:|---:|---:|
  | 2 | $z_1$ | 2 | 6 | 6 | 0 |
  | 3 | $z_1$ | 26 | 30 | 6 | 0 |
  | 3 | third basis vector | 26 | 30 | 6 | 0 |

  For each rank-one $A$, checked $AT=TA=0$, codimension two for $\ker T^2\cap\ker A$, and both mixed membership tests in §7. No failures. The zero-line models lack the CD length condition in Lemma 4; they do not refute it. The other models do not establish realizability by groups.

## Hypotheses and sources

`Skeleton.lean` matches the path: `Branch 1 1` includes minimality, $MN=P$, $W\le D$, moving $H_M$ and the ranks. `Common` compares CD bottoms. **Both** `d` and `b` are maxima. By round 6's $C_P(N)=Z(N)$, $B(G_v)=W^v$, so overgroup isomorphism gives uniform $d=1$. Thus $W^v=R$ on every line. In particular each exterior element moves $W\le D$, giving $C_P(D)\le N$ directly (also c2 H2.5, F7). The central involution inclusion from round 6 and $MN=P$ give F11. Round 2 Lemma 10 gives F13; both uses below are common characteristic rules inside $D$.

`CONTEXT.md` summarizes c3 H5.5–7 and c4 H2.3/H2.7 but does **not** separately list H2.9 or H2.10. They are in `cosci/c4/test1/report.md`, reviewed in `referee.md` (H2.9 accept/minor; H2.10 main assertion accepted, not its final remark). I checked the needed implications below rather than assuming the summary proves them. No prohibited step is needed, in particular no $b=1$ cover exclusion or assumption that isomorphisms fix $D$.

## Proof audit

1. **F17, H2.9 and Lemma 1.** For a commuting pair in $G_v$, intersect both sides with $N$ and adjoin $W$ to each. Each factor of two lost by an exterior projection is recovered on the opposite side, which meets $W$ inside $R$. Similarly in $M$ intersect with $D$ and adjoin $S$: a line moves $W$ and a full plane fixes only $U$ in $S$, of index at least four. Thus $m(G_v)=m(N)=m(M)=m(D)$, using kernel isomorphism. Optimal pairs of the smaller groups remain optimal. Replacement of the greatest/least pairs therefore gives $H_{G_v}\cap N=H_N$, $K_N=K_{G_v}W$, $H_M\cap D=H_D$, $K_D=K_M S$ (the first replaced coordinate contains the smaller top, so equals it; its optimal partner is unique). The orders of the $H_{G_v}$ agree by isomorphism, giving uniform $b=2$.

   Since $|H_N|=|H_M|$ and $H_N D=N$, the index over $H_D$ is at least four, hence exactly four and $H_M D=M$. Now $K_M\cap S=U$, $K_N\cap S=W$, so $s=2$ and $K_D=K_N S$ by equal indices. As $S$ centralizes $D$ and each bottom centralizes its own top,
   $[K_M,M]=[K_D,D]=[K_N,N]=[K_{G_v},G_v]$; the last equality uses $K_N=K_{G_v}W$, $G_v=NH_{G_v}$. Descent makes this subgroup trivial. By centralizer duality $H_D=D$, hence all tops are full by the indices. This checks the omitted H2.9 dependency without `Common` or `q = 4`.

   The decompositions now give identical square subgroups of all the centres: the extra factors $S,W$ are central in the relevant abelian bottoms and have exponent two. Descent by $Z(-)^2$ applies again. The remaining centre, dimension and weight statements follow, including $Z(P)=R$ since $Z(P)\le Z(N)$ and $Z(P)\le Z(G_v)=R$.

2. **Lemma 2.** $S\le C_N(D)$, and the pair with $D$ bounds the latter's order by $|S|$. Thus $C_P(D)=S$, and for $D\le Y\le X$ the centralizer in $X$ is precisely $S^Y$. The action factors through the stated abelian quotient because $D$ acts trivially.

3. **Lemma 3.** Read the draft's “$m(N)=8$” as $m(N)/(|D||R|)=8$. Since $T^4=0$ and $\operatorname{rank}T=2$, $\ker T^2$ strictly contains $W$. The weight bound forces exactly one dimension of growth, so $\operatorname{rank}T^2=1$; nilpotence then forces $T^3=0$. The line $T^2S$ is fixed by all operators. Normality of $U$ and the trivial action on $U/R$ give $TU\le R$; $U\cap W=R$ gives $TU\ne0$. Hence $TU=T^2S$ as claimed.

4. **Lemma 4.** Only the local length identity of H2.3 is used. Maximizing pairs are mutual centralizers; taking join on one side and meet on the other in both orders forces equality in the subgroup product bounds. Thus CD joins are products, the lattice is modular and graded, and centralizer duality reverses it. Equal optima identify $[S,D]$ with the CD lattice of $D$ (both partners lie in $D$). The two outer intervals have equal lengths by duality. Isomorphic kernels therefore have equal upper lengths; $D<N_2<N$ forces length two in $M$ too. This establishes at least one rank-one line, not three.

5. **Lemmas 5–6.** For fixed $w\in W\setminus R$, $v\mapsto [w,m_v]$ is linear into $R$ because $W/R$ is fixed and $R$ central. It is injective since every nonzero direction moves $w$. A rank-one difference has this image line; commutation with $T$ gives $AT=TA=0$. For two distinct such lines their functionals on $S$ are independent since the common kernel is $U$ of codimension two. Their image vectors are independent too, and the product term vanishes. The third difference has rank two. These functionals on $S$ need not agree merely because their restrictions to $W$ agree. Every nonzero direction has rank one or two since it kills $U$ and moves $w$.

6. **§§6–7.** The model sketch needs choices. With the notation of the screen, take $(A_1x,A_2x)=(0,z_1)$ for O8a or $(0,z_2)$ for O8b, with no other nonzero values beyond those specified. This shows compatibility with the displayed linear constraints only, not that no further argument about $S$ could succeed. For a rank-one line write $A=z_v\lambda$ and $T^2=e\mu$, where $\mu(x)=1$ and $\mu(w)=0$. Since $\lambda(w)=1$, the joint kernel has codimension two. Also $T^2+A$ has rank one iff $e=z_v$, and $T+A$ has image $\langle u,e,z_v\rangle$, of dimension two iff $e=z_v$. Lemma 2 gives precisely the listed CD members of the eight-subgroup quotient $C_4\times C_2$. The refinement by $e$ is exhaustive, but the marked intervals need not be preserved by overgroup isomorphisms.

7. **Suggested tools, not closures.** $f(D)\ne D$ by the different quotients, hence $Df(D)=N_2$ or $N$. The H2.10 suggestion is conditional: F4 follows by counting and descent by the involution-generated subgroup if no line has an exterior involution. With an exterior involution on each line, $[N,M]\le\Phi(N)Z$ would put every square in $\Phi(N)Z$ and force $\Phi(P)=\Phi(N)Z$. To see the deficit directly, put $A=\Phi(M)$, $B=\Phi(N)$. Then $A\le D$, $B\not\le D$, $|A|=|B|$, $Z\le A\cap R$. Equality $\Phi(P)=BZ$ would imply $Z\not\le B$ and $W\cap B=R\cap B$ by normality. By isomorphism $|R\cap B|=|U\cap A|\ge |R\cap A|$. Thus $[B:A\cap B]\ge 2[R\cap B:R\cap A\cap B]\ge 2[Z:Z\cap B]$, impossible since $[B:A\cap B]=[A:A\cap B]\le[BZ:B]$. The needed commutator inclusion is not proved.

**Disposition:** retain the exhaustive reduction, not a closure. No Lean theorem or `sorry` changes are justified by this draft.

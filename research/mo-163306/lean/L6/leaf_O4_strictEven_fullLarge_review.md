# L6 review — `leaf_O4_strictEven_fullLarge`

**Verdict: ACCEPT as a split only.** The two hypotheses of ΓZ in §5
really do give descent, including the advertised silent-lift specialization
at $\ell=c$. Nothing proves that either hypothesis must hold in general.
The Lean leaf stays open. In particular the S3 experiment does **not**
exhibit the class-$c$ distinct-lines case, and centrality modulo a subgroup
is not the centrality test needed in §6.

## Mechanical checks

I reran both GAP scripts cited in §8. All assertions passed; the only
diagnostics were warnings about globals in lambdas.

| Script | Counters | CPU ms |
|---|---|---:|
| `fullLarge_S0.g` | `[30053,25729,4324]` | 112719 |
| `fullLarge_S3.g` | `[4800,32]` | 18578 |

I repeated S3 recording the classes and the tested depth. **All 32**
equal-order distinct tests have $\operatorname{cl}(P)=3$, $c=r=2$,
$|\gamma_r(N)|=2$ and $|\gamma_r(G_v)|=4$. They are in SmallGroups
$(64,i)$ for $i=146,167,173,176,179$ and $(128,i)$ for $i=689,1908$.
Thus these illustrate distinct $V_v$ in the **other** class regime,
not S_I$^{\ne}$. S0 tests a product $NB$ not necessarily equal to the
ambient group. Neither test establishes the existence of a witness.

Independent GAP screen: nonabelian normal $N$ with Klein quotient and
abelian normal supplements $B$, starting at order 32 and stopping at the
CPU cap during order 64. On 26,108 triples I checked centrality and
exponent at most two of $\gamma_c(P)/\gamma_c(N)$, the two-line product
for each pair, the iterates on all three normal closures at depths $c-1,c$,
and $\gamma_{c+1}(G_v)\le\gamma_c(N)\cap Z(G_v)$. The classes were
$c$ in 25,512 cases and $c+1$ in 596. In 4,500 triples all three
$Z(G_v)\cap N$ were $Z(P)$. For $2\le r\le c$ the line propagation test
in ΓZ fired 1,248 times (common kernel-side candidate in $Z(P)$, equal
trimmed line orders and one line equal to the candidate); none of those
had all three untrimmed terms strictly larger. No assertion failed.

For a nonvacuous local check I also used $B=\mathbb F_2^6$ with two
unipotent Jordan blocks of size three for $h$ of order four,
$P=B\rtimes\langle h\rangle$, $N=(h-1)B\rtimes\langle h\rangle$.
GAP gave $|P|=256$, $|N|=64$, $c=2$, $K=N'=Z(P)$ of order four,
$[Z(N):K]=2$, and on all three lines class three, derived order eight,
$G_v'\cap Z(P)=K$. Thus the trimmed **line** test can succeed under
saturation even though every element of $G_v'$ is central modulo $K$.
This is not a test of $M\cong N$ or minimality. No Lean implementation
was submitted for this draft.

## Scope and citation audit

* `Skeleton.lean` 12425–12429 and `O4.strictEven` give $j=2$,
  $2a=e\ge16$, $I=U$, $k\ge4$; `Branch` extends `Safe`, so minimality
  and $MN=P$ are available. The index $k$ is a power of two. CASETREE's
  L4b and L5 results leave precisely $k\ge8$ with every exterior lift
  saturated at $c$. We have $c\ge3$ by CONTEXT c1 H4.4 (also the
  reviewed L3 §3 rules out class at most two here).
* The local CD notation is from reviewed L2 O4, L3 strictEven §§1–3
  and L4b fullLarge §1, **not** the derived-group notation for $F,J$
  in the older rounds. The full-product identity $[D:FL]=ej/(4a)=1$
  gives $D=FL$. With $M=DB$, $H=FB$, $J=LC$ and $[C:C_0]=2$,
  $FJ=DJ$ is the even part of $N$. $B=Z(H)$ is normal abelian,
  $T=B\cap N$, $B/T\simeq P/N$. Normality and $P'\le D$ give
  $[B,P]\le T$, $[B,L]\le T_0$, $[B,C]\le I=U$; $F,X$ centralize
  $B$. Since $U$ is elementary and centralized by $B,C$, $B^2$
  centralizes $C$, so $2B\le B\cap C_P(C)=T_0$.
* L3 §2 applies because $a>1$. In brief $C_C(F)=IW$ implies
  $Z(N)=Z(P)W$ since $I\cap Z(N)=Z(P)$ by $P=BN$.
  Orders give $Z(M)=Z(P)U$; the moved coset $wR$ and
  $C_P(N)=Z(N)$ give $Z(G_v)=Z(P)$. Squaring the centres and descending
  makes them elementary. Thus $U,W,R$ here really are the **full**
  centres, not just their involution subgroups. The index-two fixed
  subgroup on each line gives $C_B(w)=T$ for every $w\in W\setminus R$.
  These inputs use CONTEXT r6, c2 H2.5, c4 and the reviewed CD setup;
  they do not assume the withdrawn symmetric centralizer assertion.
* The descent is CONTEXT r2 Lemma 10, CASETREE F13, `Rule.transport`,
  `descent` and `Escape.common_zero` in `Skeleton.lean` 199–202,
  261ff and 1384ff. The L5 A0, Γ and Γ_J arguments are checked below
  where used. No r12 or r13 unverified result, unreviewed L3 §9, raw
  square independence or other do-not-cite item is required.

## Proof audit

**S0 and the range of Γ\*.** In A0 the extra commutator
$[\gamma_r(N),B]$ lies in $\Delta_N^rB$ by
$\gamma_r(N)-1\subseteq\Delta_N^r$ (induct using the group-ring
commutator identity). All factors are normal and $B$ centralizes the
module terms, so the induction gives
$\gamma_r(NB)=\gamma_r(N)\Delta_N^{r-1}B$ for **all** $r\ge1$.
On a line replace $B$ by $\mathbb Z[N]b_v$; the ideal absorbs the
extra group ring. Since $[B,N]\le N\cap B$, applying $c-1$ further
differences lands in $\gamma_c(N)$, and one more gives zero.
This proves S0 for $c\ge1$, as needed. The line product formula holds
at every depth by the cover of $B$ and A0. Hence equal line classes
give the class of $P$ even at depths above $c$ (L5 review's range
clarification). L5 Γ propagates containment upwards by taking further
commutators, so only saturation at $c$ needs testing.

**S1.** The action on $B/T_0$ factors through $N/FJ$ of order two,
and $2B\le T_0$ makes the square of its augmentation operator zero.
Normality of $T_0$ handles all higher powers. In fact $P'\le D$
already. Put $K=\gamma_c(N)$. Modulo $K$ each length-$(c-1)$
operator kills $T$ and hence $2B$; their images generate $V$.
Centrality is also immediate from S0. Their joint kernel on $B/T$
is zero exactly in S. This is injectivity of the map into a **space
of functions**, not pointwise injectivity for each fixed tuple.

**S2–S3.** $Z(G_v)\cap N=C_W(b_v)=R$ since no element of $wR$
centralizes the lift. If the class is $c$, all weight-$c$ terms
are in $Z(P)$; if it is $c+1$, the last line terms lie in $K\cap R$
and are nonzero by the class equality. Addition of representatives
modulo $T$ gives the three pairwise sum inclusions at depth $c-1$
modulo $K$ and at depth $c$ absolutely. Equal orders follow by
isomorphism of the lines, not by assuming that isomorphisms preserve
$N$. Equality of one pair therefore gives equality of all three;
otherwise the pairwise sum bound follows. Both S_I alternatives are
valid as a partition, not existence assertions.

**ΓZ.** An isomorphism carries the lower central terms and the centre
onto their counterparts and preserves intersections. This gives the
required transport, stronger than merely saying “characteristic.”
Hypothesis (a) gives $Q\le R$; indeed $Q$ contains the nontrivial
$\gamma_c(N)$. By S1–S2, the intrinsic line value is
$\gamma_r(G_v)\cap R$, which contains $Q$. A0 and (b) make one
value exactly $Q$; equal orders then force all three to be $Q$.
This is a nontrivial common rule in $D$, exactly the contradiction
required by `common_zero`. No preservation of $N$ by a line
isomorphism is needed.

**Silent lift.** L5 Γ_J gives equality of the kernel terms, not
directly their centre intersections. To justify §5 line 183 also for
$\ell<c$, put $K_\ell=\gamma_\ell(M)=\gamma_\ell(N)$.
The equality follows from the relative commutator rule on the
intrinsic top $J$: words of length $\ell-1\ge2$ with a $C$ difference
vanish on $B$, and the silent lift gives equality on one line,
hence all by orders, as in L5. Now
$[K_\ell,B]\le\Delta_M^\ell B=\Delta_L^\ell B=0$ since $M=HL$.
Thus $K_\ell\cap W\le C_W(B)=R\le U$, and equal intersection orders
under the kernel isomorphism give (a). The same reasoning applies
for $r>\ell$, when $\gamma_r(M)=\gamma_r(D)\le\gamma_r(N)$ and
orders give equality. For $\ell=c$ the two kernel terms are already
central in their respective kernels, so the explicitly claimed
specialization follows even without this extra argument.

## Corrections and exact residual

1. The first table overlaps. Define $E$ to mean ΓZ(a,b) holds for
   **some** $2\le r\le c$. Close $S\cap E$. For class $c$, $r=c$
   cannot work because the line value strictly contains $K$.
   The disjoint open cells, all with $k\ge8$, saturation and $\neg E$,
   are **S_I$^=$**, **S_I$^{\ne}$**, and **S_II′**. Retain the L5
   silent-lift reduction wherever applicable. No whole leaf closes.
2. Drop the two-way non-implication claim at §5 line 177. In this
   setting Γ at any allowed depth propagates to $c$, forcing every
   line and both kernels to share $\gamma_c$, hence ΓZ at $c$.
   The trimmed line test alone can be strictly weaker, as above.
3. $K\le R$ means $K\cap(W\setminus R)=\varnothing$, not merely
   that one chosen $w$ is absent. At $r=c$, (a) itself implies
   $K=\gamma_c(M)\le R$. In S_II′ the correct alternative is
   $\gamma_c(M)\ne K$ **or**, for every exterior $b$,
   $(\Delta_N^{c-1}b\cap R)\setminus K\ne\varnothing$.
   Indeed when the kernel terms agree, intersect the product with
   $R$ using $K\le R$. The extra element must be central **in $P$**,
   not just modulo $K$; the latter always holds by S0.
4. In S_I the weight-$c$ commutator is multilinear by the
   lower-central graded commutator law. Interpret “injective in its
   first slot” jointly as in S1; taking another argument equal to
   the identity refutes a pointwise reading. In §7 the size argument
   rules out kernel rules **contained in** $\gamma_c$, not every
   imaginable construction using that term. The failed approaches
   supply no additional exclusions.

# MO 163306, round 8 YES, revision 2: moved kernels over a stable intersection

## STEP 0 — mechanical screen before reading the argument

From `research\mo-163306\aletheia\r8_yes` run `python audit.py`. It checks the saved logs, including equality of the eligible and completed ID sets, consistency of the stage counts, the exact list of parameters entering the second screen and the first differing entries there. It is **not** an independent rerun of GAP. For the additional checks in this revision use `python audit2.py`.

For a direct replay, use the GAP 4.16.1 command in `CONTEXT.md` with the Cygwin working directory set to this directory. For example:

```powershell
$rt='C:\Users\hazelmak\AppData\Local\GAP-4.16.1\runtime'
$dir=& "$rt\bin\cygpath.exe" -u $PWD.Path
& "$rt\bin\bash.exe" --login -c "cd '$dir' && /opt/gap-4.16.1/gap -q -b checksmall.g < /dev/null"
```

Each named driver below is a separate invocation; its output is the corresponding `.out`. Look for `ALLDONE` on enumerations, not just absence of errors. The three `verify` drivers give `MARK`, `GROUPS`, `SHAPES`, `PDER`. `score.ps1` runs a byte-for-byte local copy of `..\..\evolve\evaluate.ps1` and `evaluate.g` to keep the generated driver in this directory. Run scores sequentially, e.g. `.\score.ps1 cand_256_53064`. GAP's float printer can emit `19.` rather than JSON's `19.0`.

**Replay caveat.** GAP can choose different conjugacy representatives. Compare the base sets and per-base histograms, ignoring timing fields; do not require bytewise equality of `ROW` arrays. The first verifier observed this specifically in `high2`. `postall.g` and `posttail.g` replay the **saved** representatives, not automatically the ones from a new scan. Keep new logs separate from the originals or regenerate the second-stage inputs from the new stage-5 rows before checking exact array agreement. The verifier did not independently finish every rerun (notably `high3` and `bases128`); see `review_1.md`.

| Driver or file | Expected screen |
|---|---|
| `checksmall.g`, `checkrank.g` | 19 direct examples at ambient orders 16 through 512; 7 abelian-model batches through ambient order 1024 |
| `targeted.g` | 14 fixtures, including abelian bases of orders 32 and 64, and a nonabelian base of order 64 |
| `bases128.g`, `scan128a.g`, `scan128b.g` | 2328 bases checked for eligibility; 140 + 103 completed IDs; no stage-5 rows |
| `order256b.g`, `scan256a.g`, `scan256b.g` | 34 distinct extension bases; 23 + 3 completed IDs; 192 stage-5 rows |
| `info256.g`, `bases256c.g`, `high1.g`, `high2.g`, `high3.g` | rank ranges; 466 IDs checked for eligibility; 16 + 89 + 128 completed IDs; 818 stage-5 rows |
| `postall.g`, `posttail.g` | 834 + 176 profiles checked, all separated |
| `cand_128_1621.g`, `cand_256_53064.g`, `cand_256_53089.g` | `.eval` scores 87.142857, 87.142857, 80.714286; all `valid:false` |
| `verify128.g`, `verify256.g`, `verify256c.g` | Direct checks of the designated kernels, in that order |
| `cand_chain_22.g`, `cand_chain_42.g`, `cand_chain_24.g`, `cand_chain_44.g` | Evaluator scores 19, 19, 77.5 and 83.928571, respectively; all `valid:false` |
| `chain22.g`, `chain42.g`, `chain24.g`, `chain44.g`; `line22.g`, `line44.g` | Direct checks of the rank-five examples and the two endpoint characteristic-subgroup tests |

## Result and scope

**No witness found.** In these moved families $d(D)\ge4$ at every order. This revision strengthens the bound to **$d(D)\ge6$ if $D/D'$ is elementary abelian** (Lemma 5b). The finite computation excludes F1 and F2 at $|D|=128$, including the old timeouts and capped groups. At $|D|=256$ it excludes all ranks at least six and a specified sample at ranks four and five. Together with the new lemma this also excludes all elementary-abelianization bases of order 256. **It does not close order 256.** `cand_256_53064.g` has identical kernel element-order profiles, isomorphic derived groups and centres, but classes 4 and 5.

`CONTEXT.md` includes rounds 6 and 7. The family definitions follow `r7_yes/draft_2.md` with `r7_yes/review_2.md`. The exclusions use the supplied lower bound $|M'|=|N'|\ge16$ from `r6_no/review_2.md`, further partial disproof A–E, following `r6_no/draft_2.md`, Corollary 10. The strict-order argument of round 1, Theorem B, needed here is proved again in Lemma 2. The **computational** conclusions are conditional on those inputs, the GAP SmallGroups and automorphism computations, and the correctness of the enumeration and screening programs. No symmetry of $C_P(M)$ and $C_P(N)$ is assumed.

## 1. Construction and filters

Use right conjugation, $x^y=y^{-1}xy$, and $[x,y]=x^{-1}x^y$. Let $V=\langle b,c\rangle=C_2^2$, $c=b^t$, $c^t=bc$, $|t|=3$, so $V\langle t\rangle=A_4$. Use the same letters for the automorphisms induced on $D$. Choose $\alpha\in C_{\operatorname{Aut}D}(A_4)$ and $d\in D$ fixed by $\alpha,b,t$ with $\alpha^4=\operatorname{Inn}(d)$, meaning $x^{\alpha^4}=x^d$. Adjoin $z$ acting as $\alpha$, commuting with $A_4$, with $z^4=d$. Set
$$
P=D\langle z,b,c\rangle,\quad N=D\langle z\rangle,\quad
M=D\langle bz^2,c\rangle .
$$
F1 is $d=1$; F2 permits arbitrary admissible $d$, **including** 1. Nonidentity-$d$ counts do not assert that the extension cannot split after changing lifts. In particular $d$ need not be central in $D$: it is $\hat z^4d^{-1}$, not necessarily either factor, that is central in the following construction.

**Lemma 1 (construction, round 7 Lemma 6).** These data give $|P|=16|D|$, $M\cap N=D$, normal kernels of the required quotient types, and pairwise isomorphic overgroups above $N$.

*Proof.* First form the semidirect product with complement $C_{4|d|}\times A_4$; $\alpha^{4|d|}=1$. For the cyclic generator $\hat z$, $\hat z^4d^{-1}$ centralizes every generator, has order $|d|$ by projection and powering, and generates a subgroup disjoint from $D$. Quotient by it and take the preimage of $C_4\times V$ modulo $D$. In that quotient the two specified kernels correspond to complementary subgroups of types $C_2^2,C_4$. The three-cycle fixes $N$ and permutes the three nonzero lines of $P/N$. Its conjugation gives the required isomorphisms. Rotating gives the other two moved kernels, so one marking suffices. This does not treat the fixed complement $D\langle b,c\rangle$. $\square$

**Lemma 2 (derived and action filters).** With $Y=D/D'$ written additively, put $W=D/N'$, $Q=D/M'$. Then
$$
N'/D'=(\alpha-1)Y,\qquad M'/D'=(b\alpha^2-1)Y+(c-1)Y.
$$
In a witness $A_4$ acts faithfully on $W$, hence $|W|\ge8$, with equality only for $C_2^3$. Also $Z(M)\le D$.

*Proof.* The lifts in each kernel commute. Factoring out $D'$ and all commutators with the indicated lifts makes that kernel abelian, and the displayed sums are precisely those commutators. They are invariant under the respective commuting operators. The $A_4$-action on $W$ is defined because $\alpha$ commutes with it.

If this action is not faithful, its kernel contains $V$ (the three involutions are conjugate, and a normal subgroup containing a three-cycle also contains nontrivial commutators with $V$). Thus $P/N'$ is abelian. Then $M'=N'=P'$ by equality of orders. Here is the strict-order argument of round 1, Theorem B: in $A=P/P'$ let $X=M/P'$ and $E=N/P'$. They are isomorphic. For $L=A[2^k]$, the indices $[A:X+L]$ and $[A:E+L]$ agree because the first equals $|2^kA|/|2^kX|$ and similarly for $E$. At the first $k$ for which $L$ has nontrivial image in $A/X=C_4$, its image has order two since $2L$ lies in $X$. Consequently exactly one of the three index-two overgroups of $E$ in $A$ contains $L$; the other two have fewer elements killed by $2^k$. But $G_i'=P'$ since $N\le G_i$, contradicting isomorphic abelianizations. This proves faithfulness. Among abelian groups of order at most eight only $C_2^3$ can have automorphism group containing $A_4$: the others have automorphism-group orders in $\{1,2,4,6,8\}$. Finally any element of $M\setminus D$ acts on $W$ as a nonidentity element of $V$, so cannot centralize $D$. $\square$

**Lemma 3 (abelian base; strengthened).** If $D$ is abelian, $V$ acts faithfully on $W$, and $M$ has an abelian normal subgroup $F$ with $M/F\cong C_4$, then $M'$ is elementary abelian of order at most four. In particular no witness here has abelian $D$.

*Proof.* If $DF<M$, then $F\ne D$ by quotient types and $|D:D\cap F|=2$. In $M/F$, the image of $c$ has order at most two, hence belongs to $DF/F$. Thus $bz^2$ must map to a generator, and $d=(bz^2)^2$ generates $DF/F$. Consequently $D=\langle D\cap F,d\rangle$. Every member of $F$ centralizes $D\cap F$ and also $d$ (fixed by the lifts, with $D$ abelian). But $F\setminus D$ is nonempty and its members act nontrivially on $W$, a contradiction.

Hence $DF=M$. As both factors are abelian and normal, $[D,F]\le D\cap F\le Z(M)$. The commutator pairing is biadditive on $D/(D\cap F)\times F/(D\cap F)\cong C_4\times C_2^2$. Its values generate $M'$, so pairing the cyclic generator with two involutions gives two generators of order at most two. In a witness an isomorphism $N\to M$ supplies such an $F$ by transporting $D$, contrary to the given lower bound. This proof avoids any choice of a lift inside a transported subgroup of $N$. $\square$

**Lemma 4 (norm and fixed space).** Write $F_0=Y/2Y$, $T=F_0^{\langle t\rangle}$, $X=\alpha-1$ on $F_0$. In a witness
$$
\bar d\in X^2T.
$$
If $Y$ is elementary abelian, $\bar d\ne0$, so $\dim T\ge3$ and $d(D)\ge5$. In particular F1 cannot have elementary abelian $Y$.

*Proof.* The involution $c$ lies in $M\setminus D$. Counting involutions and subtracting the common $D$ shows that $N\setminus D$ contains one too. It must be $z^2x$ for $x\in D$, so $d\,x^{\alpha^2}x=1$. Modulo $\Phi(D)$ this gives $\bar d=X^2\bar x$. Apply $1+t+t^2$ to both sides: this fixes $\bar d$, commutes with $X$, and projects to $T$ in characteristic two. If $Y$ is elementary and $d\in D'$, then $M^{ab}$ is generated by elements of order dividing two, whereas $N$ surjects onto $C_4$. Thus $\bar d\ne0$. Since $X^4=0$, $X^2T\ne0$ requires $\dim T\ge3$.

For ranks we use Burnside's basis theorem in its usual form $d(D)=\dim_{\mathbb F_2} D/\Phi(D)$, with $\Phi(D)=D'D^2$. Here is a direct proof of the automorphism step on the abelian group $Y$. If $t$ acts trivially on $F_0$, write $t=1+L$ on $Y$ with $LY\subseteq2Y$. Whenever $LY\subseteq2^jY$ for $j\ge1$, $(2L+L^2)Y\subseteq2^{j+1}Y$. Squaring $1+L$ thus increases $j$ by at least one, and iteration gives $t^{2^a}=1$ on $Y$ once $2^{a+1}Y=0$. As $t^3=1$, this makes $t=1$ on $Y$ and hence on $W$, contradicting Lemma 2. Thus $t$ has a nonfixed summand of dimension at least two, by irreducibility of $s^2+s+1$ over $\mathbb F_2$. $\square$

## 2. A rank obstruction independent of the size of $D$

**Lemma 5.** No moved F1/F2 witness has $d(D)\le3$.

*Proof.* By Lemma 4's argument $t$ acts nontrivially on $F_0$. If $\dim F_0\le3$, the nonfixed summand has dimension two and is irreducible (the polynomial $s^2+s+1$); the fixed summand has dimension zero or one. A commuting 2-power order operator $\alpha$ must be the identity on $F_0$: on the irreducible summand the invertible commuting maps are $\mathbb F_4^\times$, and the fixed summand admits only the identity. Hence $d\in2Y$ in additive notation by Lemma 4. Write $r=\dim F_0$. Modulo squares and commutators the ranks of $N,M$ are respectively $1+r$ and $2+\dim(F_0/[F_0,V])$. Indeed the sole power relations beyond those of $D$ are $z^4=d$ in $N$ and $(bz^2)^2=d,\ c^2=1$ in $M$; none now imposes a mod-two relation. Equality forces $\dim[F_0,V]=1$. This invariant line is impossible if $r=2$, and if $r=3$ it must be the fixed line. Thus $F_0/[F_0,V]$ is irreducible of dimension two.

Now put $B=Y/4Y$. Since $(\alpha-1)B\subseteq2B$, expanding $\alpha^2$ gives $\alpha^2=1$ on $B$. Consequently $Q/4Q=R:=B/[B,V]$. The mod-two reduction of $R$ is the irreducible module just obtained. Every abelian group here with a $t$-action decomposes as the direct sum of its fixed group and the image of $t-1$, by the idempotent $(1+t+t^2)/3$ (three is invertible). This decomposition respects quotients and reduction modulo two. In particular $R$ has no nonzero fixed element: a nonzero fixed summand would have nonzero mod-two reduction. Hence $d$ maps to zero in $R$, and
$$
M^{ab}/4M^{ab}\cong R\times C_2^2 .
$$
The left side surjects onto $C_4$ since $N$ does. Thus $2R\ne0$, and multiplication by two from the irreducible $R/2R$ onto $2R$ forces $|2R|=4$. It follows that $R=C_4^2$.

Write $B=S\oplus U$ for its fixed and nonfixed summands. Then $S$ is cyclic nontrivial, and $U$ has two generators and exponent dividing four. Since $S$ maps to zero in $R$, $U$ surjects onto $R$ and hence maps isomorphically. Thus $[B,V]=S$. On $S$ the three conjugate involutions of $V$ act identically since $t$ acts trivially there; as the third is the product of the first two, all act trivially. Each $(v-1)B$ then has exponent at most two: $v$ fixes its image and $v^2=1$. So $S=C_2$ and $d$, being fixed and in $2B$, is zero in $B$.

Finally $\alpha$ fixes $S$ and preserves $U$. On $U$ the image of $\alpha-1$ lies in $2U$, an irreducible module, so has order one or four. Therefore $|B/(\alpha-1)B|$ is 32 or 8. The order of $N^{ab}/4N^{ab}$ is four times this since $d=0$ in $B$. Neither 128 nor 32 equals $|R\times C_2^2|=64$. $\square$

The independent `rank.g` check works on all abelian $Y$ of rank at most three and orders $1,2,4,\ldots,64$. It uses `AllHomomorphismClasses` in a permutation copy of $\operatorname{Aut}Y$, all commuting $\alpha$ of order dividing four, and all fixed $d$ satisfying the norm equation in $Y$. Faithfulness on $W$ is imposed. The `RANK` vector counts bases, faithful embeddings up to conjugacy, retained tuples and mod-two matches. There were 21 mod-two matches across these batches; each failed modulo four. This tests the rank argument on abelianization models, not a census of nonabelian lifts.

**Lemma 5a (parity test).** If $\alpha^2=1$ on $B=Y/4Y$ and the $t$-fixed summand of $B$ has exponent dividing two, the marking cannot be a witness.

*Proof.* The norm in Lemma 4 gives $d=-2x$ in $B$. Projecting to the fixed summand gives $d=0$ there, hence in $B$ since $d$ is fixed. As in Lemma 5, the reductions modulo four of the two abelianizations are
$$
M:\ B/[B,V]\times C_2^2,\qquad N:\ B/(\alpha-1)B\times C_4 .
$$
Both quotients of $B$ are $t$-modules. In either quotient the doubles are an image of $2B$, which has no fixed summand. Thus each has even-dimensional doubles, by the order-three decomposition applied over $\mathbb F_2$. The extra factors give different parities. $\square$

For example, at rank four the fixed summand of $Y$ must contain an element of order at least four. Indeed if $T=0$, then $\bar d=0$, and on $F_0$ the operator $\alpha$ is linear over $\mathbb F_4$ on a space of dimension two. Consequently $\alpha^2=1$ there by unipotence. The mod-two kernel ranks are then $2+\dim(F_0/[F_0,V])$ and $1+\dim(F_0/XF_0)$, different by parity because both quotients have only nonfixed constituents under $t$. Otherwise $\dim T=2$ and the nonfixed part has dimension two, so $\alpha$ acts trivially modulo two on the latter. Its square acts trivially modulo four on that summand. If the fixed summand of $Y$ has exponent at most two, $\alpha^2$ is also trivial there by unipotence in dimension two, and Lemma 5a applies.

`targeted.g` directly exercises Lemma 3 without waiting for an isomorphism: for $|D|=32,64$ it finds respectively 8 and 16 abelian cyclic-quotient subgroups in the faithful pairing examples, all with $|M'|=4$. Nonfaithful controls give 16 and 32 proper-product cases, all centralizing $D$. For Lemma 5, bases $C_4^2\times C_2$ with $\alpha$ identity or inversion on $C_4^2$ give mod-four orders $(64,128)$ and $(64,32)$ despite equal ranks; a nonabelian base of order 64 gives $(64,128)$. The six `parity` rows exercise Lemma 5a. These are tests of implications, not examples satisfying the witness hypotheses.

### Lemma 5b (rank five with elementary abelianization)

**No moved F1/F2 witness has $Y=D/D'\cong C_2^5$.** The argument uses two characteristic subgroups, not an assumption that isomorphisms preserve $D$. In particular, there is no upper bound on $|D'|$ in this lemma.

**Step 1: the action on $Y$.** Assume a witness and write $H=D'$. Use additive notation on $Y$, suppressing the bar on the image of $d$. We have $d\notin M'/H$: otherwise the abelianization of $M$ would have exponent at most two. By Lemma 4,
$$
Y=T\oplus U,\qquad T=\langle x,y,d\rangle,\qquad Xx=y,\quad Xy=d,\quad Xd=0,\qquad U=(t-1)Y .
$$
Indeed $\dim T=3$, $\dim U=2$, and $X^2x=d\ne0$ forces the indicated basis. On the irreducible $U$, $\alpha$ is trivial as in Lemma 5.

For $v\in V$ write $x^v=x+a_vy+e_vd+u_v$ with $u_v\in U$; the coefficient of $x$ is one since $X^2x^v=d$. Then $y^v=y+a_vd$. The map $v\mapsto a_v$ is additive and constant on the three nonidentity elements by rotation, so is zero. The action on $\ker X/\langle d\rangle\cong U$ kills $V$ (a homomorphism from $A_4$ to $\mathrm{GL}(2,2)$ cannot be injective). Thus $(c-1)U\subseteq\langle d\rangle$, necessarily zero since $d\notin M'/H$. Rotation gives pointwise fixation of $U$ by $V$. Now $e_v$ is additive and rotation-invariant too, hence zero. The map $v\mapsto u_v$ is linear and intertwines the two rotations. It is nonzero by faithfulness on $W$ and therefore an isomorphism. In particular
$$
M'/H=\langle u_c,u_b+d\rangle,\qquad N'/H=\langle y,d\rangle .
$$

**Step 2: the first commutator layer of $D$.** Set $K_0=[H,D]H^2$, $A=H/K_0$. In $D/K_0$ this is central elementary abelian. The commutator map $\beta:Y\times Y\to A$ is alternating bilinear with values spanning $A$, and the square map $q:Y\to A$ is well defined with polar form $\beta$. These statements follow by collecting products with central commutators: changing a lift by an element of $A$ changes neither commutator nor square. Both maps respect all the actions.

Put $h=\beta(x,y)$, $i=\beta(x,d)$, $j=\beta(y,d)$, and $k=\beta(u_b,u_c)$. These four fixed vectors span $A^t$: the other generators are images of $U$ paired with $x,y,d$, and have zero projection under $1+t+t^2$. On $A$ put $\Delta=\alpha-1$. Bilinearity gives
$$
\Delta h=i+j,\qquad\Delta i=j,\qquad\Delta j=\Delta k=0.
$$
Write $q(x)=a h+a_1 i+a_2 j+a_3 k$. Equivariance gives
$$
q(y)=h+\Delta q(x),\qquad
q(d)=j+\Delta q(y)=i+a j .
$$
Since $\alpha$ fixes $d$, applying $\Delta$ to the latter equality gives $j=0$. Since $V$ fixes $q(d)=i$, it follows that $\beta(U,d)=0$ by replacing $x$ by $x+u_v$ in $i$. Likewise $q(y)=h+a i$ is fixed by $V$, so $\beta(U,y)=0$. Thus $V$ fixes $h,i,j,k$ and hence $q(x)$. Expanding $q(x+u_v)=q(x)$ gives
$$
q(u)=\beta(x,u)=:p(u)\qquad (u\in U).
$$
This is linear, so $\beta(U,U)=0$. Consequently $A=\langle h,i\rangle\oplus p(U)$, a direct sum of fixed and nonfixed parts, $V$ fixes $A$ pointwise, and $\Delta A\subseteq\langle i\rangle$, $\Delta^2=0$.

If $p=0$, use $R(B)=[B',B](B')^2$. We have $K_0\le R(M),R(N)$ since $H\le M',N'$ and $D\le M,N$. Step 1 gives $R(M)\le H$ but $R(N)\not\le H$ since $Xy=d$. Also $R(N)$ contains $H$: modulo $K_0$ both $h$ and $i$ are commutators with lifts from $N'$ by Step 1, and they span $A$ in this case. Thus $|R(N)|>|R(M)|$, impossible. From now on $p$ is injective by irreducibility.

**Step 3: a characteristic subgroup detects the two rotations.** For a group $B$ write
$$
E(B)=\{g\in B:g^2\in B'\},\qquad
L(B)=[E(B)',B]\,(E(B)')^2 .
$$
Here $E(B)$ is the inverse image of the two-torsion in $B^{ab}$, so both constructions are characteristic and preserved under isomorphism. We have $E(M)=D\langle c\rangle$ because $(bz^2)^2=d\notin M'$, and $E(N)=D\langle z^2\rangle$ because $D^2\le H$ and $N/D=C_4$. Thus both $E(B)'$ contain $H$, and modulo $H$ they are the lines $\langle u_c\rangle$ and $\langle d\rangle$, respectively. In particular $K_0$ lies in both $L$'s.

In $N/K_0$, $E(N)'/K_0$ is generated by $A$ and the actual element $d=z^4$ modulo $K_0$. The latter commutes with $z$, has square $i$ and has commutators with $D$ in $\langle i\rangle$. Also $[A,z]=\Delta A\subseteq\langle i\rangle$. Hence $|L(N)/K_0|\le2$.

For $v\in V$ and $u\in U$ let $\lambda(v,u)=[\tilde u,v]\bmod K_0$, for any lift of $u$ to $D$. This is well defined since $V$ fixes $A$. It is bilinear because $V$ fixes $U$, the values lie in $A$, and both $V$ and $D$ centralize $A$ modulo $K_0$. It respects $t$. As a lift of $u_v$ take $\tilde x^{-1}\tilde x^v$, inverted by $v$. Therefore
$$
\lambda(v,u_v)=q(u_v)=p(u_v)
$$
(the inverse of a square has the same image in $A$). Polarizing shows $\lambda(b,u_c)=\lambda(c,u_b)$. Write $\delta=\lambda(b,u_c)$. Rotating by $t$ gives $\delta^t=\lambda(c,u_b+u_c)=\delta+p(u_c)$. On $p(U)$, $t-1$ is invertible, so the nonfixed component of $\delta$ is $p(u_b)+p(u_c)$.

It remains to check the shift by $z^2$. For a lift $\tilde u$ of any $u\in U$, the image of $[\tilde u,z]$ lies in $A$. Thus $[\tilde u,z^2]\bmod K_0$ lies in $\Delta A\subseteq\langle i\rangle$. This value depends only on $u$ since $\alpha^2$ fixes $A$. It is additive by centrality of $A$ in $D/K_0$, and $t$-equivariant, hence zero from the nonfixed $U$ to a fixed space. Taking a lift of $u_c$ **in $E(M)'$**, its commutators with $\tilde x$ and $bz^2$ consequently give $p(u_c)$ and $\delta$ in $L(M)/K_0$. Their nonfixed components are independent. Hence $|L(M)/K_0|\ge4$, contradicting the bound for $N$. $\square$

Combining Lemmas 4 and 5b gives the claimed rank-six lower bound for elementary $Y$. This proof uses no independence of raw lift squares outside the class-two quotient where it was explicitly established.

## 3. Exhaustive enumeration within the stated families

**Lemma 6 (transversal search).** For $A=\operatorname{Aut}D$, the following enumeration misses no eligible marked construction, up to conjugating its data.

1. Use representatives of the classes of order-three elements in one Sylow 3-subgroup of $A$. For each such $t$, use representatives $\alpha$ of conjugacy classes in $C_A(t)$ having order dividing $|D|$.
2. With $C=C_A(\alpha)$ and $L=C_C(t)$, run through a right transversal $Lx$ in $C$, setting $b=x^{-1}x^t$. Keep involutions satisfying $b b^t=b^{t^2}$, nontrivial on $W$, once per $L$-orbit. Set $c=b^t$.
3. For each tuple use every $d\in D$ fixed by $\alpha,t,b$ with $\alpha^4=\operatorname{Inn}(d)$.

*Proof.* Every order-three element is conjugate into the chosen Sylow subgroup; possible repetitions are harmless. The remaining conjugacies in step 1 fix $t$. Since $D$ is nonabelian, $D/Z(D)$ is noncyclic, and every element order in it divides $|D|/4$ (its cyclic subgroup has index at least two, and $|Z(D)|\ge2$). Thus $\alpha^4$ inner implies $\alpha^{|D|}=1$; there is no order-eight cutoff. The map $x\mapsto x^{-1}x^t$ is constant on $Lx$, and every admissible $b$ arises by taking $x=c$, since $c^{-1}c^t=c(bc)=b$. Conversely the retained relation gives commuting distinct involutions $b,b^t$ rotated by $t$; their product has order two, and the generated group with $t$ is $A_4$. Conjugating by $L$ fixes $\alpha,t$ and bijects the allowed $d$ sets, so retaining one $b$ from each orbit is valid. $\square$

**Lemma 7 (cheap separators).** For $k=2,4,\ldots$ a power of two, the order of $H^{ab}/kH^{ab}$ is
$$
\min(k,s)^{4/s}\,[D:H'D^k\langle d^{\max(1,k/s)}\rangle],
\qquad (H,s)=(N,4)\ \text{or}\ (M,2).
$$
Here $D^k$ denotes the subgroup generated by $k$th powers. For a coset $yD$ of order $m$ in $H/D$ and $x\in D$,
$$
|yx|=m\,\big|y^m x^{y^{m-1}}\cdots x^y x\big|.
$$

*Proof.* In the abelianization the $D$ image is $D/H'$, and the other generators commute, with exactly the power relations of Lemma 5 (their images in $H/D$ are independent). Modulo $k$th powers the cyclic factor of order $s$ contributes $\min(k,s)$ choices; its $s$th power $d$ imposes the displayed additional relation on $D/H'$, obtained by taking the least common multiple of $k,s$. The extra generator $c$ for $M$ contributes another factor two. The second formula follows by multiplying out $(yx)^m$; the order of $yx$ is divisible by $m$. $\square$

`screen.g` uses permutations on the elements of $D$. It requires $16\le |N'|\le |D|/8$, and $\Phi(D)\le N'$ at the upper endpoint by Lemma 2. At order 128 the endpoints coincide; $W$ is a three-dimensional quotient of $F_0$ on which $t$ fixes a line. Thus $F_0$ must have a fixed vector too (apply $1+t+t^2$ to a lift), explaining the preliminary test $[F_0,t]\ne F_0$. `Tight8` in the high-rank run additionally requires an involution over $z^2D$, and for elementary $Y$ requires $d\notin\Phi(D)$ and $\dim T\ge3$ (Lemma 4). These are necessary, not heuristic.

The script computes the two derived subgroups **inside $D$**, then compares their orders, abelianizations of the kernels via Lemma 7, derived-group `IdGroup`, and involution counts outside $D$, in that order. The last test compares $z^2D$ with $cD$ plus twice $bz^2D$; rotation equates the two shifted counts.

`shape.g` reconstructs each surviving action and checks its relations. It compares the element-order distribution outside $D$, then class, then centre size. For $N$ use inversion to pair $zD,z^3D$. For class start at $D$ and iterate $K\mapsto[K,D]\prod_u[K,u]$ with the lifts of the outside generators. The first step is $H'$ and subsequent steps give the lower central series: modulo $[K,D]$ the images of $k^{-1}k^u$ are additive in $k$ because $K\le D$, and the generated subgroup is stable under the lifts since their commutators with any element of $K$ belong to it. Thus generators of $K$ suffice. For centrality of $yx$, $y$ a chosen product of the commuting lifts, require $x$ fixed by all of them and $(w^y)^x=w$ on generators $w$ of $D$. `small.g` compares these formulas with actual groups, checks the norm and centre constraints and compares the transversal with brute force on small automorphism groups. `IdGroupsAvailable(512)` is **false** here (`info256.out`); `IdGroup` was used for the much smaller derived groups. No row survived to require full kernel `IsomorphismGroups`.

## 4. Finite results

The columns record the first separator, except that “next” counts rows needing `shape.g`. Counts are parameter rows, **not** distinct groups. `DONE` gives the two five-entry histograms, then counts of $t$, filtered $\alpha$, $\alpha$ with some possible $d$ before checking $b$, transversal entries, retained $b$ orbits and tested tuples, followed by elapsed seconds.

| Sample | $d$ | derived order | kernel abelianization | derived ID | involutions | next |
|---|---|---:|---:|---:|---:|---:|
| 128, all eligible | 1 | 430 | 124 | 80 | 0 | 0 |
| 128, all eligible | nonidentity | 954 | 284 | 336 | 8 | 0 |
| 256, extensions | 1 | 3904 | 1510 | 1592 | 672 | 88 |
| 256, extensions | nonidentity | 18912 | 8230 | 4824 | 2528 | 104 |
| 256, rank 6 or 7 | 1 | 4424 | 5626 | 1230 | 916 | 16 |
| 256, rank 6 or 7 | nonidentity | 18756 | 15712 | 4190 | 2080 | 802 |

**Order 128.** `bases128.g` visits all 2328 IDs. It skips abelian groups, rank below three, $|D'|>|D|/8$, and automorphism groups of order prime to three. These skips follow from Lemmas 2, 3 and 5 (the script retains rank three as a control). Exactly 243 eligible IDs finished; all 33 F1 timeouts, 11 F2 timeouts, eight named caps and the omitted tails are included. No automorphism size cap. In particular 1121 yielded no admissible $b$, 2221 no eligible $\alpha$, and 2327 eight nonidentity-$d$ rows all failing abelianization. Among all 2216 rows only 1621 reached involutions; 1620 already fails on **derived-group ID**, a stricter check than derived abelianization.

**Order 256.** `order256b.g` forms $D_0\times C_2$ and all $(D_0\times C_4)/\langle(u,z^2)\rangle$ for central involutions $u$ of bases $D_0$ with IDs 1617, 1618, 1620, 1621, 1602, 1639, 1640, 2169, 1121, 2221 and 2327 at order 128. Of 34 distinct resulting IDs, 26 pass eligibility. Of their 192 second-stage rows, 96 fail element orders, 24 class and 72 centre size. Separately GAP `SmallGroupsInformation(256)` identifies 55626–56091 as all rank-six and rank-seven IDs. Of 466, 233 pass eligibility; of the 818 second-stage rows, 810 fail element orders and eight centre size. The two samples overlap in nine eligible bases; do **not** add their totals as distinct searches. Their union has 250 eligible IDs. The lower-rank eligible sample is precisely 6853, 27524, 27537, 53039, 53040, 53059–53064, 53089–53091 and 53136–53138.

## 5. Scored candidates and the remaining gap

Each `cand_*.g` uses `build.g`, gives the designated tuple via `Marking8()` and returns its ambient group via `Candidate()`. In the first three files the lists encode the images of GAP's minimal generators under $\alpha,b,t$ by positions in `AsList(D)`; the last integer indexes $d$. The evaluator maximizes over markings, so the direct checks, **not** the score, establish the following facts. All three of these markings have $|P'|=64$, $|J|=4$.

| Base | $\lvert P\rvert$ | score | common derived ID | obstruction in the marked kernels, $M$ then $N$ |
|---|---:|---:|---|---|
| $(128,1621)$ | 2048 | 87.14 | $(16,11)$ | 64 vs 80 elements squaring to one, including identity; class 4 vs 5 |
| $(256,53064)$ | 4096 | 87.14 | $(16,11)$ | class 4 vs 5 despite identical element orders and cyclic centres of order four |
| $(256,53089)$ | 4096 | 80.71 | $(16,10)$ | elementary centres of orders 32 vs 16 despite identical element orders and class three |

For 53064 both kernels have abelianization $C_4\times C_2^4$, 160 elements squaring to one, and respectively 96, 416 and 256 elements of orders 2, 4 and 8 outside $D$. The base, not necessarily the marking, is a central product: `order256b.g` obtains `IdGroup` equal to `[256,53064]` for both quotients in §4 with $D_0$ of ID 1620 or 1621 (see the two `CENTRAL` lines in `order256b.out`, checked by `audit2.py`). Merely making the full order distributions agree does not remove the class difference.

### A second construction: lifting Step 1 of Lemma 5b

The suffix $mk$ of `cand_chain_*.g` specifies $m,k\in\{2,4\}$. Let $D$ be the generalized dihedral group on $C_m\times C_k^2\times C_2$, generated by $y,u,w,d$ in that order, with inverting involution $x$. Define the actions by the following rows of images in the order $x,y,u,w,d$:
$$
\begin{aligned}
\alpha &: (xy,yd,u,w,d),\\
b &: (xu,y,u^{-1},u^2w^{-1},d),\\
t &: (x,y,w,(uw)^{-1},d).
\end{aligned}
$$
Use $z^4=d$. Each row preserves the defining relations: the abelian factor is mapped invertibly to itself, and every element of its $x$-coset inverts it and squares to one. The last row has order three. For the middle row, squaring fixes $x,u$ and sends $w$ to $u^{-4}w=w$. With $c=b^t$, direct substitution gives $x^c=xw$, $u^c=u^{-1}w^2$, $w^c=w^{-1}$ and $bb^t=b^{t^2}$ (on $x,u,w$ the common images are $x(uw)^{-1},uw^2,u^2w$). The first row commutes with the others and its fourth power is the identity, as required for central $d$. `chain.g` and `build.g` also check the action by constructing the homomorphism and quotient. Here $D'$ is the subgroup of doubles of the abelian factor, and $D/D'$ is precisely the five-dimensional module of Step 1, with $U$ generated by the images of $u,w$. These are tests of the obstruction after imposing the linear action, not assertions that the involution count or norm condition holds for every lift.

All four have kernel abelianizations $C_4\times C_2^3$. Entries are in the order $M,N$; $\Phi(B')$ is the Frattini subgroup of the derived group. In these checks $K_0=1$.

| Suffix | Base ID | Score | Derived IDs | Orders of $R$ | Orders of $\Phi(B')$ |
|---|---|---:|---|---|---|
| 22 (control) | $(32,51)$ | 19 | $(4,2),(4,2)$ | 1, 2 | 1, 1 |
| 42 | $(64,261)$ | 19 | $(8,5),(8,2)$ | 1, 4 | 1, 2 |
| 24 | $(128,2172)$ | 77.5 | $(16,2),(16,14)$ | 4, 2 | 4, 1 |
| 44 | $(256,29630)$ | 83.93 | $(32,21),(32,45)$ | 4, 4 | 4, 2 |

The score-19 lines are evaluator exclusions, **not** the derived orders for the designated markings. The control has equal numbers of involutions but classes two and three. For 44 even $|R|$ agrees, but the new $L$ has orders **4 and 1** (`line44.out`); the control exercises the $p=0$ alternative with $|L|=1,1$ (`line22.out`). The `T` columns in `chain*.out` are a separate diagnostic $[B',E(B)](B')^2$, not $L(B)$.

**Open.** In these moved families the unsearched order-256 possibilities are at ranks four and five with **non-elementary** abelianization in both ranks. At rank four the $t$-fixed summand must also have exponent at least four. Larger bases, other extensions (notably twisting the $V$ lifts), and configurations without such a cycling symmetry remain open. An isomorphism of the marked kernels in any admissible construction would suffice by Lemma 1. None of the computations excludes other markings on arbitrary groups, nor do they settle MO 163306.

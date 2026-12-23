# Adversarial review — L4b `leaf_O2`

**Verdict: minor (split only).** Both claimed (α) closures are correct. The quotient identification and the “equivalently” in §2 are false, but neither is used in the valid proof. There are further corrections to the side claims below. **In fact (β) also closes in both rows**, by using the given kernel isomorphism rather than demanding an intrinsic kernel rule. Keep (γ) and the other eight L3 rows open; do not replace `leaf_O2` by a proof of `False`.

## Mechanical screen first

- I reran `leaf_O2_omega.g` with an internal eight-minute guard. The counters at orders 16 and 32 were respectively `(markings,H-checks,bad) = (16,80,0), (416,7520,0)`. They are **cumulative**: line 98 double-counts order 16. The guard fired at `SmallGroup(64,200)` with cumulative `(4124,97324,0)`; order 64 is incomplete. The script tests only support, squares and monotonicity, not CD optimality, kernel transport or descent.
- In the two split models of `L2/leaf_O2_check.g` I added checks for $R=C\cap W=C^P$, $W=C_{K_N}(N)$, $Z(M)=C^M$, $Z(G_i)=W\cap K_i$ of index two in $W$, $K_i=CZ(G_i)$ and no involutions off $H$. All passed at $(q,|P|)=(2,2048),(4,8192)$. Both have $|Q|=2$ and derived orders $4,8$ for $M,N$, so neither tests a witness.
- Independent quotient controls: take $P=C_4\times((C_r\times C_r)\rtimes C_2^2)$ with coordinates $(t,a,b,v)$, $M=\ker t$, $N=\ker v$, and $H$ the kernel of $(t\bmod 2,a+b\bmod 2)$. The three actions $(r,\text{action})=(2,\text{trivial}),(4,\text{independent coordinate inversions}),(4,\text{trivial})$ gave counts of involutions outside $H$ in $(N,G_1,G_2,G_3)$ of $(4,8,8,8),(0,8,8,16),(0,0,0,0)$. All were on the even nonzero line. In the third control all three nonzero classes in each group attain minimum exterior order four. These are tests of the split and of a possible tie, not examples with the required CD tops or isomorphisms.
- For binary commuting square-zero strictly triangular matrices $X,Y$ in dimensions 2–4, I tested the inclusion $Y(\ker X)\subseteq YC$ and equality when the ranks agree (181 rank-matching pairs, 145 nonzero images). An additional dimension-six example with both ranks two and independent source planes mapping onto the same plane also passed. For the noncentral-plane observation below, enumerating planes in dimension five with $R=\langle e_1,e_2,e_3\rangle$, $U=R+\langle e_4\rangle$ and $X:e_4,e_5\mapsto e_1,e_2$ gave eight eligible pairs and no failures. These are local checks; the proof of rank equality in the transport argument is by isomorphism.

## Inputs and §1

`Skeleton.lean` gives minimality, $MN=P$, $W\le D$, $B\not\le D$, ranks $(2,1)$, $H\not\le N$ and $HM<P$. The external inputs are the Case 2 quotient, Lemma A, r2 Lemma 10, c3 H5.5–6 and c3 H6 in `CONTEXT.md`; none is on either exclusion list. The L2/L3 transport steps are local deductions, not additional unverified CONTEXT assumptions. In particular this is not the r12/r13 order-8192 “O2”. No transfer of a marked $N$ by overgroup isomorphisms is assumed.

Here is my recheck of the local prerequisites. Each line fixes a hyperplane of $W$: the indices are at most two and any two fixed spaces intersect in $R$ of index four. For a commuting pair in $P$, intersect both entries with $N$ and adjoin $W$; each lost projection of size $1,2,4$ is compensated by the opposite fixed-space index. This works also for $G_i,N$ and $M,D$ because $W\le D$ centralizes $D$. Thus the maximum weights agree, using $M\simeq N$. Optimal pairs are mutual centralizers; join/meet of two pairs in opposite coordinates preserves optimality by the product-of-orders inequality. This gives extreme pairs, nested tops and reverse-nested bottoms. Replacing the extreme pairs gives $H\cap N=F$, $K_N=CW=K_iW$, $B\cap D=A$ and $T=K_MW$. Their abelian bottoms have common squares by these products, inclusions and isomorphism; nontrivial common squares descend, so all are elementary.

A moving lift in $H$ fixes $C$ and has rank one on $W$. Adjoining it to $F$ and taking the fixed hyperplane of $K_N$ gives an optimizer on that line. Since $F=H\cap N$, the line top has index two over $F$, hence all do by isomorphism. Thus $HN=P$, $B_i=H\cap G_i$, $[H:F]=[H:B]=4$. Also $F\not\le D$ or it would optimize in $D$ and lie in $A$, contradicting $[F:A]=[B:A]>1$. Hence $HM=K$ and $[H\cap M:B]=2$. The equal weights give $[K_M:C]=[K_N:C]=4$. For $x\in(H\cap M)\setminus B$, a fixed subgroup of index at most two in $K_M$ would optimize or beat the maximum with $\langle B,x\rangle>B$. Thus $C_{K_M}(x)=C$. Transport gives $\alpha(C)=K_N^\xi$ and the stated intertwining.

**Lemma Z holds.** Since $C$ is elementary, $Z(P)\le C$ gives $Z(P)=R$; conversely $C\cap W$ centralizes $HN=P$. The extra factor $W_0$ in $K_N$ is central in $N$ and $C^N=C^Q=R$, proving (2). Part (3) follows from the fixed subgroup of $x$ just proved and $MH=K$. Do not interpret “$\langle x\text{-dual}\rangle$” as a single generator: $K_M/C$ is a plane. For (4), $K_i=C(W\cap K_i)$ since $C\le K_i\le CW$. The second factor centralizes $NB_i=G_i$ and $C^{G_i}=R$; thus $Z(G_i)=W\cap K_i=C_W(G_i)$, of the asserted index. All three consequences follow. Use $\dim C=u+c$ in the old L2/L3 convention; the new table reuses $c$ for a different number.

## §§2–3: proof and corrections

**Line 68:** $M/B\simeq N/F=Q$ via $\alpha$, **not** $Q_0$. Restricting the codomain of $M\to P/H$ gives a surjection $M/B\to Q_0$ with kernel $(H\cap M)/B$ of order two. This is $f$ under the preceding identification.

**Line 73:** $\alpha^{-1}(\chi(N))H=\chi(M)H$ is automatic for every rule. For example $\chi(X)=X$ gives it while $f(Q)=Q_0\ne Q$. The correct equivalent condition is

$$
\chi(M)H=\chi(N)H,
$$

since their images modulo $H$ are $f(S_N)$ and $S_N$. Retain the actual hypothesis $f(S)=S$.

**With that hypothesis the proof is valid.** The commutator rule is invariant. The factors beyond $C$ in $K_N,K_i$ are central in the respective groups. Since $H$ centralizes $C$, equality of images in $Q$ suffices to compute the same commutator $J=[C,\widetilde S]$ in $N,G_i$. The preimage of $S$ strictly contains $H$, so cannot centralize $C$ by CD duality; thus $J\ne1$. It is normal in $P$ and contained in $C\le D$. Directly,

$$
\alpha(J)=\alpha([C,f(S)])=[K_N^\xi,S]\le [K_N,S]=[C,S]=J .
$$

The equality of orders gives $\alpha(J)=J$; there is no pointwise fibre assumption. Isomorphism invariance gives exactly $\alpha([K_M,\chi(M)B])=[K_N,\chi(N)F]$, so the kernel and overgroup values all equal $J$. This is literally `descent` with the same rule twice. For general finite groups define the minimal-exterior-order example to return $H_X$ when $X=H_X$, and use elements whose orders **divide** $2^k$ for the power rule.

**Both (α) cases.** In the two stated rows $Q$ is Klein and $\xi\notin Q_0$, so $f$ fixes the unique nonidentity element $y$ of $Q_0$. All involutions are in $K$ by the cyclic quotient. Hence $1\ne S_N\le S_{G_i}\le Q_0$ forces every image to be $Q_0$. This proves the claimed closure and its equivalent formulation in $M$. The three cases are disjoint and exhaustive because $P=\bigcup G_i$ and $H\cap G_i=B_i$. For line 110 at $k>1$, require **only** the $y$-class among nonzero classes to be hit, not merely that it attains a minimum: a tie can give all of $Q$.

### Further closure: both (β) cases

If some $G_i$ has an involution off $B_i$, every $G_j$ does: the CD top is intrinsic. Thus $S_{G_j}=Q_0$ for all $j$, without needing $S_N\ne1$. Put $J=[C,K]$. It is nontrivial, normal in $P$, lies in $D$ and satisfies $\alpha(J)=J$ by the preceding transport calculation with $S=Q_0$. The rule $[K_X,\Omega_1(X)H_X]$ gives $J$ in all three overgroups, so every overgroup isomorphism preserves $J$. The given $\alpha$ itself induces $M/J\simeq N/J$. The two ambient quotients are unchanged and the intermediates are exactly $G_j/J$ by correspondence. This gives a smaller witness, impossible.

This last argument is **not** a direct call to `descent` with that same kernel rule: in (β) its value in $N$ is trivial. Use the quotient proof of `descent` with just the kernel transport equality for the chosen $\alpha$ instead of `A.image_iso`. The proof uses no unproved extension of isomorphisms. Consequently a single test $\Omega_1(P)\le H$ suffices in each row; only the true branch (γ) survives.

### Side claims, lines 112–120

Write $t\in N$ for a lift of $\xi$ (one may take $\alpha(x)$), $X=\xi-1$, $Y=y-1$. The L3 decomposition follows from the intertwining: $\operatorname{codim} C^Q=\operatorname{codim} C^y+2=4$, $\operatorname{codim} C^\xi=2$, so $C=C^\xi+C^y$. Thus $XY=YX=0$ and $XC,YC\le R$. Also $(\xi y-1)C=XC+YC=L$ by evaluating on the two summands. Since $\alpha(YC)=YC$ and $\alpha(E)=XC$, we obtain $E\le Z(M)$ and $[K_M,M]=E+YC$. If $E\le L$, the last sum would equal $L$ by size and the rule $[K_X,X]$ would descend. Hence $E\not\le L$; likewise $YC<L$ since $YC\le[K_M,M]$.

The map $kC\mapsto[k,x]$ is injective, with image in $C$ since $x^2\in B$. It is $P$-equivariant because $x^pB=xB$ for all $p$ (the normal section $(H\cap M)/B$ has order two) and $B$ centralizes $K_M$. Thus $E$ is normal, the action factors through $Q$ and $y$ acts trivially. **Lines 117–118 confuse $x$ with $t$**: $x\in H$ implies $[C,x]=[E,x]=1$. If $E\not\le R$, the correct line is $E\cap R=[E,t]\le XC$, since the nontrivial involution on the plane $E$ has equal image and kernel for its difference. The intersection rule is L3 §4.3's intersection of the commutators for the two minimum-index lines, not simply $[K_X,X]\cap Z(X)$. The two lines are intrinsic as an unordered pair since their indices are $4,4$ versus $2^{e'}>4$, $e'=\dim L$.

In particular, **if $e'=3$ and $E\not\le R$ this intersection does descend**: $E\cap YC$ is a line since $\dim(E+YC)=3$. It lies in $E\cap R\le XC$, hence equals $XC\cap YC$, also a line. These are exactly the rule values in $M$ and in $N,G_i$ respectively. For $e'=4$ the intersections vanish and provide no descent. For $\xi\in Q_0$ and $n=2$, $f^2=0$ as claimed (also in R2.2).

## §§4–6 and disposition

- **Restrict §4's marked-line calculation to R1.1.** R3.1 has $q=4$, so $B$ projects onto the entire plane, no line contains it, and $x$ can be taken in $D$. For both rows $H=K$, so $H/D\simeq C_2^3$ and the square statement follow from Case 2 directly, with $hD$ the nontrivial even element of $N/D$. Normality of the $B_i$ alone is not the reason. Also $T=K_MK_N$ since $K_N=CW$ and $T=K_MW$.
- For $q=2$ one has $D=A$, $B/D=\langle mD\rangle$, $M/B$ of order two. Every involution of $M$ lies in $B$ because $\alpha$ takes $M\setminus B$ outside $F=N\cap K$. Comparing $M,N$ after subtracting $D$ gives $\iota(m)=\iota(h)$. Comparing the three overgroups off $N$ gives the remaining equalities and positivity by c3 H6. Finally $B_1=BF$ so $K_1=K_M\cap K_N$ by taking mutual centralizers in $P$ at the common maximum.
- §5 is valid with the actual stability hypothesis and equality of all necessary images. For $\xi\notin Q_0$, $f|_{Q_0}$ is bijective. The weaker overgroup-only argument also works if every $S_{G_i}=Q_0\ne1$ in this situation. Existence of some stable subgroup alone does not supply a rule. No unconditional sibling transfer follows.
- **Keep `leaf_O2` open.** The draft's accounting is relative to informal L3 rows, not the 13 skeleton leaves. With the (β) argument there is no net growth even in the informal row count: R1.2a and R3.2a now require $\Omega_1(P)\le H$ and, if $e'=3$, $E\le R$. The other eight rows have no new unconditional closure here.

# L5 adversarial review — `leaf_O2`

**Verdict: major (partial result only).** Lemma 3.1 is true after deleting a false assertion about the kernel rule. The quotient sketches are repairable and actually **exclude (γ2b)**. The proposed residual list misses a support pattern, overlaps in others, and the global search filter would discard eight untreated rows. Do not adopt §§4–5 or close `leaf_O2`. A corrected split and a stronger partial descent are below.

## Mechanical screen

I reran `leaf_O2_screen.g` unmodified: exit 0, `DONE bad=0`, no time guard, both tuples reproduced. Its counters are cumulative and it skips abelian groups. The order-32 tuple is `(112,0,0,0,0)`. The order-64 tuple `(4032,10752,114688,0,0)` therefore means **3920** new markings, not 4032. The order-32 vacuity is only for nonabelian groups: the direct product in Lemma 2.1 itself supplies an abelian control. T4 counts occurrences, not distinct elements: it minimizes on $G_i\setminus B_i$ **before** filtering out $K$. It does not impose (γ), compute CD data, test kernel isomorphism, or verify the descent.

I also enumerated the following local controls in Python before relying on the split. These are tests of implications from specific inputs, **not witnesses**.

* In $C_4\times C_8\times C_4^2$ use coordinates $(t,d,a,b)$, take $M=\ker t$, $N=\ker(a,b\bmod 2)$ and $H=\ker(t,d+a\bmod 2)$ (both coordinates of the last map modulo two). All involutions are in $H$. At $k=2$ the exterior counts in the four classes $(H,y,\xi,\xi y)$ for $(a,b)\bmod2=(0,1),(1,0),(1,1)$ were respectively $(32,0,32,0),(0,32,0,32),(0,32,0,32)$. Thus equal exterior totals and the square restrictions **alone** do not give lines 128–129. There is a valid intrinsic argument below.
* In $P=\operatorname{UT}_3(\mathbb Z/4)\times C_2^2$, take $N$ the first factor, $M$ the kernel of the first superdiagonal coordinate, $H$ the kernel of the parities of the two superdiagonal coordinates. The three overgroups are isomorphic, all involutions lie in $H$, and the order-dividing-four counts in each overgroup are $(32,32,32,0)$, exterior counts $(16,16,16,0)$. Indeed the fourth power has upper-right entry $2ab\bmod4$ for superdiagonal entries $a,b$. **Both short classes, but not the third, are hit.** This is missing from §4. It persists on adjoining a binary normal module with the prescribed ranks: on $\mathbb F_2^u\oplus\mathbb F_2^2\oplus\mathbb F_2^2$ let $X,Y$ map the last two summands respectively onto the first two and last two axes of the first summand, zero elsewhere, acting by $1+X,1+Y$ via the parities. For $u=3,4$ I obtained commutator orders $(1,4,4,8)$ and $(1,4,4,16)$, and counts in the extended $N$ of $(2048,2048,2048,0)$ and $(4096,4096,4096,0)$. These controls do not assert that the designated $H$ is the CD top.
* In both binary examples $Y(\ker X)=YC$. For $S_G=\langle y\rangle$ the commutator has order four; for $S_N=1$ it has order **one**, not four. Enumerating the nonempty support triples compatible with a fixed third class and permutation of the two short classes gave 19 labelled patterns: 4 aligned single-short, 12 mixed single-short, 1 with no short and 2 with both shorts.

## Scope and sources

`Skeleton.lean:4344` is about a **minimum** Case-2 witness in `Branch 2 1` with $H\not\le N$, $HM<P$. This is not the order-8192 O2 in r12–13. I checked the inputs against `CONTEXT.md` (Case 2, Lemma A, r2 Lemma 10, c3 H5.5–6), `CASETREE.md` F3, F13, F15–17 and the L2/L3/L4b O2 reviews. No banned higher-order argument, nilpotency-length assertion or assumption that an overgroup isomorphism preserves $N$ is needed. The equal-count statement for arbitrary $k$ follows directly by subtracting $c_k(N)$ from the equal $c_k(G_i)$; the L5 hint states the involution instance.

**Lines 21, 27:** use $B=H_M$, **not** $H\cap M$. Put $I=H\cap M$; then $[I:B]=2$. Otherwise $x$ does not exist and $\alpha(B)=F$ fails. With the L2 notation $A=H_D=B\cap D$, $F=H_N=H\cap N$, $B_i=H_{G_i}=H\cap G_i$, $[H:F]=[H:B]=4$, $[B:A]=[F:A]=q$. These follow from the common maximum and replacement by intersecting with $N$ (respectively $D$) and adjoining $W$, as in L4b review. In particular $F\not\le D$ or it optimizes in $D$ and lies in $A$, impossible. Restrict the Klein quotient notation and rank assertions to R1.2a/R3.2a.

For clarity on the local transport: $C_{K_M}(x)=C$ since a fixed subgroup of index at most two would optimize or beat the maximum with $\langle B,x\rangle>B$. Hence $\alpha(C)=K_N^\xi$ and $\alpha(E)=XC$ since $K_N=CW$ with $W$ central in $N$. The action intertwines by $f$ and $f(y)=y$, so $\alpha(YC)=Y(K_N^\xi)\le YC$, hence equality by size. The two codimensions two and codimension four of the joint fixed space give $C=C^\xi+C^y$. Thus $XY=YX=0$, $(\xi y-1)C=XC+YC=L\le R$. As in L4b, $[K_M,M]=E+YC$ has dimension $e'=\dim L$ by transport; equality with $L$ would descend. This gives $E\not\le L$ and $e'=3$ or $4$. Line 36's extra $Z\subseteq E$ lacks a general justification for $q=4$ (the L2 hyperplane argument uses $q=2$); omit it. The other transport facts and the corrected $\chi(M)H=\chi(N)H$ agree with L4b. The inherited rows and the trichotomy in lines 52–55 are correct, with (β) understood disjointly. The union in line 57 is all of $P$.

## §2 — repair and stronger square conclusion

Since $|F|=|D|=|P|/16$ and $F\not\le D$, $D\not\le H$. Thus $HD=K$, $[D:A^*]=2$ for $A^*=D\cap H$, and $[A^*:A]=q/2$. The diagonal map

$$
P/A^*\hookrightarrow P/D\times P/H=(C_4\times C_2^2)\times C_2^2
$$

proves abelianity and controls **all** squares. Since $t\notin K$ (not merely $t\notin D$), $t^2\in N\cap H=F$ and $t^2\notin D$. Thus $F/A^*=\langle t^2A^*\rangle$. For every $g\notin K$ one has $g^2D=t^2D$ and $g^2\in H$, so **$g^2\in t^2A^*$**. For $g\in K$, $g^2\in A^*$. This proves the sketches without GAP or a fibre claim. In particular (γ2b) is impossible at every order; also $t^2d\in N\le G_i$ for every $i$, contrary to the suggested line restriction.

The image of $H/A^*$ in $P/D$ is $K/D=C_2^3$. Choose $h_v\in I$ lifting $v\in M/D$, possible because $M=ID$ by $HD=K$. Then $I/A^*\simeq M/D$, **not** $I/B$, and $B_i/A^*=\langle t^2A^*,h_{v_i}A^*\rangle$. Together $t,d$ and two basis lifts generate the order-32 quotient, of type $C_4\times C_2^3$. For $q=4$, $BA^*=I$ by $B\cap A^*=A$ and orders. Line 82 conflates indices: $F/A^*$ has order two, $B_i/A^*$ and $I/A^*$ order four.

Corollary 2.2 now follows, with the corrected $B$: for $z\in xB$, $z^2\in B$ by $M/B\simeq Q$ and $z^2\in D$ by $M/D$, so $z^2\in A$. But $\alpha(z)^2\in t^2A^*$ is outside $D$, hence outside $A$. The count equalities use $\alpha(xB)=tF$ and $\alpha(B)=F$.

## §3 — keep the conclusion, replace Step 3

Steps 1–2 are correct: $K_i=C(W\cap K_i)$ with the second factor central in $G_i=NB_i$, and the preimage of $Q_0$ is $G_i\cap K$. Thus the intrinsic overgroup rule gives $J=YC$ in every $G_i$. **Step 3 is false as a rule computation:** $S_k(N)\le Q_0$ could be trivial, in which case $\sigma_k(N)=\sigma_k(M)=1$. L4b's (β) review explicitly warns about this.

Instead $1\ne J\le R\cap D$ is normal in $P$ and $\alpha(J)=J$ by the transport above. The chosen $\alpha$ induces $M/J\simeq N/J$; the overgroup isomorphisms induce $G_i/J\simeq G_j/J$. Correspondence gives exactly the required intermediates and the ambient quotients are unchanged. This contradicts minimality. This is the **quotient proof**, not `descent` with the same kernel rule. It proves Lemma 3.1 even without (γ), as already anticipated in L4b review §5. Under (γ) its $k=1$ hypothesis is vacuous. For the $\xi y$ line the rule returns $L$, but $\alpha^{-1}(L)=E+YC\ne L$; the nonclosure in Remark 3.3 is justified.

## §§4–5 — corrected exhaustive residuals in the two rows

The minimum $k_0$ is common because the tops $B_i$ are intrinsic, not simply because the exterior totals agree. At **every** $k$ let $D_i,T_i,U_i$ count elements of order dividing $2^k$ in the **whole** cosets $dB_i,tB_i,tdB_i$. The fixed-space indices on $K_i$ are $4,4,2^{e'}$. Thus isomorphisms preserve the third coset and permute the other two. Consequently $U_i$ and $\{D_i,T_i\}$ as an unordered multiset are independent of $i$. Subtracting the common $c_k(tdF)$ and $c_k(dF)+c_k(tF)$ respectively proves lines 128–129. But $U_i>0$ need not mean $s_i>0$ by definition. Moreover a subgroup image $S_k=Q$ does not specify which of its three nonidentity classes were hit by individual elements.

**Stronger closure.** If isomorphisms between the three overgroups can be chosen carrying the $y$-class to the $y$-class, they carry its commutator $YC$ to itself and the same quotient proof applies. In particular, if at any one $k$ exactly one of the two short classes is hit and it is the **same** one in all three groups, this holds, whether that class is $y$ or $\xi$ and whether or not $\xi y$ is hit. More generally it holds when $D_i$ is constant and $D_i\ne T_i$. It also holds if any one overgroup has an automorphism swapping the short classes: postcompose isomorphisms into that group as needed. Thus any survivor has no such automorphism and a genuine $2+1$ split of orientations: identify each group with a reference group; the image of its $y$-class then does not depend on the chosen isomorphism, and the three images cannot all agree.

At $k_0$ put $p=\mathbf1_{U_i>0}$ and let $m$ be the number of positive entries among $D_i,T_i$. Both are common, and $p+m>0$. After the preceding closures the following disjoint **necessary** cells remain (subject also to the all-$k$ exclusions):

| $m$ | $p$ | Remaining support |
|---|---|---|
| 0 | 1 | Only $\xi y$. |
| 1 | 0 or 1 | The unique hit short class differs across the groups (swap). |
| 2 | 0 or 1 | Both short classes, including the omitted case $p=0$. |

For a swap, $c_k(dF)=c_k(tF)=0$ by inclusion in the respective missing cosets. The count in $xB$ is therefore zero. Since $\alpha(I)=F\cup tF$ and $M=I\sqcup dI$, one has $c_k(dI)=c_k(dF)+c_k(tdF)$, proving lines 142–145 under the whole-coset interpretation. The original (γ2) overlaps (γ4) and possibly (γ3). In (γ-N), containment and equal subgroup sizes do give the stated dichotomy, but $S_k(N)=Q_0$ precludes a swap and $S_k(G_i)=Q$ does not require a hit on $\xi y$.

Cross this table with $e'=4$ or $e'=3,\ E\le R$. In the latter case also remove $E\cap YC=XC\cap YC$: the intrinsic intersection of the two short-line commutators is then a common **nonzero** line in all five groups and descends. For $e'=3,\ E\not\le R$ this equality was already established in L4b. Failure of this specific rule says nothing about all other rules.

Finally §5 is scoped only to R1.2a/R3.2a. The weak order bound there is harmless ($C\le A^*$), but “non-uniform” is not necessary: even identical support on all three groups may fail to distinguish the two short classes. **Keep the eight other L3 rows unchanged.** No sibling closure follows without the corresponding intrinsic line data and kernel stabilization.

# O9 — construction log

## Shape

Write $S=B(D)$, $A=H_D$, $L=D\cap H_N$, and use $K_X$ for the CD bottom, not the even maximal $K=M\Phi(P)$. Choose $t\in N$ generating $N/D=C_4$ modulo $D$, and lifts $x,y$ of a basis of $M/D=C_2^2$. Then $P=\langle D,t,x,y\rangle$. In the proposed branch:

1. $m(D)=m(M)=m(N)=m(G_i)$, $H_M\cap D=A$, $[H_M:A]=[H_N:A]=4$ and $[L:A]=[H_N:L]=2$.
2. $K_N\le K_D\le D$. In fact $S\le K_N$: otherwise $(L,K_NS)$ is a commuting pair in $D$ of weight at least $|H_N||K_N|=m(D)$, making $L>A$ optimal in $D$.
3. Each $H_{G_i}$ contains $H_N$ with index two and meets $N$ in $H_N$. Its lift $h_i$ of the $i$-th direction acts on $K_N$ with fixed subgroup $K_{G_i}$ of index two. Common characters mean all three fixed subgroups equal one $K_0$.

These are the replacement conclusions of c3/test1 H5.5. Briefly, in a commuting pair in $M$, intersect both sides with $D$ and adjoin $S$ to both. Each loss of two (line) or four (plane) forces a gain of at least that order on the opposite side, since each line moves $W$ and $[S:U]\ge4$. In $G_i$ use $N,W$ instead. Thus the weights agree (using $M\simeq N$), and CD extrema nest by preservation of optimal pairs. Applying replacement to the extremal pairs gives the stated intersections since any larger intersection would beat the greatest member in the smaller group. Isomorphism gives equal top orders between kernels and between overgroups, so the maxima defining $b,d$ are attained on all lines.

## Obstruction: common characters force $s\le1$

Put $H=C_P(K_0)$. Then $H\cap G_i=H_{G_i}$ by duality, $H\cap N=H_N$, and $HN=P$. The parity map $P\to P/K=C_2$ on $H$ factors through $H/H_N=C_2^2$, since $H_ND/D$ has order two in $N/D$. At least one nonzero line has even parity. Thus for some $i$, $H_{G_i}\le K$.

Now $U/R$ has order two, $R$ is central, and $M$ fixes $U$ pointwise. The generator $t$ acts on $U$ by an automorphism whose square is trivial: $u^t=u r_u$, $r_u\in R$. Hence $K=M\langle t^2\rangle$ centralizes $U$ and is exactly $C_P(U)$ since $U>R$. As $U\le S\le K_N\le N$, the even line gives $U\le C_{G_i}(H_{G_i})=K_0$. Consequently $H\le C_P(U)=K$.

Since $H_N\le H$ already projects onto $K/M$, each of the three exterior lifts in $H$ can be multiplied by an element of $H_N$ to lie in $M$. These adjusted lifts and $D$ generate $M$ and centralize $S\cap K_0$. Thus $S\cap K_0\le U$, while $[S:S\cap K_0]\le[K_N:K_0]=2$. This contradicts $s\ge2$. There is **no exact O9 construction**, regardless of order. This argument does not assume the common character on $K_N$ extends to $K_D$, nor that $K_N$ is elementary.

### If commonness is dropped

Under the same shape with $b=2$, exactly one of the three $H_{G_i}$ must contain an odd lift. Indeed for $w\in W\setminus R$, the map $P/N\to R$ given by $gN\mapsto[w,g]$ is a homomorphism because $W/R$ has order two and $R$ is central. It is injective since every line moves $W$. Put $z_i=[w,h_i]$, the three distinct nonzero vectors of its image plane. As $K_{G_i}$ is a hyperplane in $K_N$ missing $w$, on $S\le K_N$ the action difference is $[a,h_i]=z_i^{\lambda_i(a)}$ for characters $\lambda_i:S\to\mathbf F_2$. For $u\in U\setminus R$, every odd lift has $[u,h_i]=[u,t]\ne1$, which can equal only one $z_i$. If all lifts are even, their product lies in $N\cap K=DH_N$ and fixes $S$. Thus $\sum_i \lambda_i(a) z_i=0$ additively for every $a\in S$, forcing the three restrictions equal. Their common kernel has index two in $S$ and is fixed by $M$ after adjusting the lifts as above, again impossible. This proves the parity assertion without extending the characters beyond $S$.

## Adjacent construction tests

The tests below relax an incompatible condition rather than treating a high score on some other marking as evidence for O9.

Each file in `yes_leaf_O9` gives a confluent power–commutator presentation. In the marking returned by its `O9*Mark()` function, $C=\langle b,c,w,a,u,z_1,\ldots,z_j\rangle$ is elementary abelian ($j=3$ or $4$), $D=C\langle\ell\rangle$, $M=D\langle x,y\rangle$, $N=D\langle t\rangle$, and $P/C=C_4\times C_2^3$. Here the generator $b$ is unrelated to the branch index. All four have $MN=P$, the prescribed quotients, $C_P(N)=Z(N)$, faithful action on $N^{ab}$, both derived orders at least 16, $r=d=1$, $s=2$, $q=4$, and imageN $=2$. In each, $A=K_D=C$, $K_N=S$, $H_N=C\langle\ell,t^2\rangle$. The two extra axes of $S/U$ are $wU,aU$.

| File | Order, rank | Evaluator best | Intended marking, raw | Failure on the intended marking |
|---|---:|---:|---:|---|
| `cand_1.g` | 8192, 5 | 61.4286 | 53.9286 | The actions of $x,y$ send $w$ to $wz_1,wz_2$ and $a$ to $a,az_2$. All three CD indices are 2, but the fixed hyperplanes are distinct, with the $xy$ line odd. $M$ is class 2 with derived order 16, $N$ class 4 with derived order 32. The three overgroups differ in class statistics. |
| `cand_2.g` | 8192, 4 | 68.9286 | 61.4286 | A rank-two pencil on $w,a$ and $[u,t]=z_3$ outside its image plane ensure no lift centralizes a hyperplane in $S$. The three bottoms agree, but $b=1$. The overgroups differ only in conjugacy-class/order statistics among the 14 tests. Kernel derived orders 64 and 32 disagree. |
| `cand_3.g` | 8192, 4 | **80.7143** | 57.1429 | Adding $[x,\ell]=az_3$ and $[y,x]=c$ balances both derived orders at 16 and both abelianizations at $C_4\times C_2^5$. The kernel exponents still differ, 4 versus 8; the three overgroup derived orders are 64, 32, 64. As in 1, $b=2$ but three distinct bottoms. |
| `cand_4.g` | 16384, 5 | 74.2857 | **74.2857** | Moving $[\ell,t]$ into $C_C(t^2)$ and twisting powers yields two class-3 kernels of exponent 4, abelianization $C_4^2\times C_2^4$, and derived order 16. However $\gamma_3(M)$ has order 2 versus 4 in $N$, and overgroup classes are 3, 4, 4. Again $b=2$, with three distinct bottoms. |

In 1–3 the exponent defect is structural **for these presentations**, not a general O9 lemma. Since $M/C$ and $C$ are elementary, $\exp M\le4$. In $N$, $(t\ell)^2=t^2 u b^\ell$ and $(t\ell)^4=[b,t^2]\ne1$ since $u,[b,\ell]$ centralize $t^2$. In 4, $M'=\langle a,cz_4,z_1,z_2\rangle$ has commutator with $M$ generated by $z_2$ alone. In contrast $N'=\langle c,u,z_1,z_2\rangle$ yields both $[c,\ell]=z_2$ and $[u,t]=z_1z_2$.

**Verification.** From `research\mo-163306`, run `pwsh -File .\evolve\evaluate.ps1 .\lean\L2\yes_leaf_O9\cand_1.g 900` (similarly 2–4). The global evaluator optimizes over all markings, explaining the higher first three scores. An initial non-prime relative order for $t$ caused a GAP pcgs error before scoring; all files now use a separate $t^2$ generator. Run `lean\L2\yes_leaf_O9\check.g` in GAP from that same working directory to reproduce the intended-marking data. It enumerates every subgroup of each small quotient $X/C$ and verifies $|Y||C_C(Y)|\le |C|^2$ for $C\le Y\le X$. For a commuting pair $(J,L)$ in $X$, $J\cap C\le C_C(LC)$ and conversely; multiplying the two bounds for $JC,LC$ proves $m(X)=|C|^2$. Since $C$ is optimal, the CD top contains it and is found exactly by joining the equality cases. The raw column uses the 14 invariant comparisons without any eligibility filter. No isomorphism test was necessary once an invariant differed.

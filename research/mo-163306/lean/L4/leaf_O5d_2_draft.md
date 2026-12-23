# leaf_O5d_2: closed by the uniform two-chain argument (O1 §§1–4 at rank one)

**Status: PROVED (informal).** The proof below derives `False` from the hypotheses of
`leaf_O5` alone: `c : w.Branch 1 1`, `hb : w.b = 1`, `plane : w.HM ⊔ w.N = ⊤`,
`hs : 2 ≤ w.s`, `middle : w.imageN = 2`. The escaping hypothesis `h : O5.escaping w` is **not used**.
Minimality (`c.minimal`) is also **not used**. It is the argument of `L3/leaf_O1_draft.md` §§1–4,
whose review is ACCEPT, which itself remarks that "the same proof closes O5". Here every
rank-dependent step is re-derived at $r=d=1$, and the three differences from O1 are flagged (**Δ1–Δ3**).

Consequences for the tree are in §6. In short, `leaf_O5d_1`, `leaf_O5d_2`, and in fact `leaf_O5`, all
follow from one theorem `O5_uniform` with the five hypotheses above. The split `split_O5` and
the O5a–c leaves then become unnecessary for closing O5, though they are harmless.
No sub-branches remain.

## 0. Notation and unpacking

Notation:
- $P$ is the ambient group, with $M,N\trianglelefteq P$ of index 4 and $D=M\cap N$.
- Fullness (`Branch` ⊇ `Safe`: $M\sqcup N=\top$) gives $M/D\simeq P/N\simeq C_2^2$ and $N/D\simeq P/M\simeq C_4$.
- The three intermediates $N<G_v<P$ ($v$ a line of $P/N$) satisfy $M\cap G_v=:H_v$, with $[H_v:D]=2$.
- $f:M\to N$ is a fixed isomorphism.
- $U=\Omega_1Z(M)$, $W=\Omega_1Z(N)$, $S=\Omega_1Z(D)$ (`SD`), $R=U\cap W$.
- $m(X)=\max|B||E|$ over elementwise-commuting pairs $B,E\le X$. $\mathcal C(X)$ is the CD lattice, with top $H_X$ and bottom $K_X$.
- $A=H_D$, $C=K_D$.

Hypotheses used:

| hypothesis | meaning used |
|---|---|
| `c.safe` | $W\le D$ |
| `c.rank` (`Rank 1 1`) | $r=\log_2[W:R]=1$, $d=\max_v\log_2[W:W^{G_v}]=1$ |
| `hb : b = 1` | $\max_v [H_{G_v}:H_{G_v}\cap H_N]=1$, i.e. $H_{G_v}\le H_N$ for every $v$ |
| `plane` | $H_M N=P$ |
| `hs` | $s=\log_2[S:U]\ge2$ |
| `middle` | $[H_ND:D]=2$ |

Facts cited:
- **F8**: $C_P(N)=Z(N)$, so $W^{G_v}=W\cap Z(G_v)$.
- **F10**: $U\le D$.
- **F11**: $d$ is independent of $v$; this is an isomorphism invariant of $|B(G_v)|$.
- **F15**: the CD basics. $\mathcal C(X)$ is a modular sublattice whose joins are products. $K_X=Z(H_X)=C_X(H_X)$. Duality is $Y\mapsto C_X(Y)$. The extrema are characteristic. The interval lemma: if $D\trianglelefteq X$ and $m(D)=m(X)$, then $\mathcal C(D)=\mathcal C(X)\cap[K_D,H_D]$. Finite modular lattices are graded.

Nothing else is used.

## 1. The CD inputs at rank one

**(a) Line gain (Δ1: the gain is 2, where O1 had 4).**
1. $d=1$ gives some $v$ with $[W:W^{G_v}]=2$.
2. By F11 the index is the same for all $v$, so $[W:W^{G_v}]=2$ for every line.
3. Take $y\in G_v\setminus N$. Then $G_v=N\langle y\rangle$, and $N$ centralizes $W$. Hence $C_W(y)=W\cap Z(G_v)=W^{G_v}$ by F8, so $[W:C_W(y)]=2$.
4. Every $y\in P\setminus N$ lies in some $G_v$, namely $G_v=N\langle y\rangle$.

(Also $R\le W^{G_v}$, since $R$ is central in $MN=P$. With $r=1$ this forces $W^{G_v}=R$ for **every** $v$. Only nontriviality is used below.)

**(b) Plane gain (Δ2: this uses `hs`, where O1 used $W$).**
1. $U\le Z(M)$ and $U\le D$ (F10). So $U\le Z(D)$, and since $U$ is elementary, $U\le S$.
2. $S$ is elementary, so $C_S(M)=S\cap Z(M)=S\cap U=U$.
3. Hence $[S:C_S(M)]=2^s\ge4$.

**(c) $m(G_v)=m(N)$ and $H_{G_v}\le N$ (Δ3: equality comes from `hb`, not from strict gain).**
1. Let $(B,E)$ be a commuting pair in $G_v$. Replace it by $((B\cap N)W,(E\cap N)W)$. This pair commutes because $W$ is central in $N$.
2. $W\cap B\le C_W(E)$, so
   $$|(B\cap N)W|\ \ge\ \frac{|B|}{[B:B\cap N]}\,[W:C_W(E)].$$
   The same bound holds with $B$ and $E$ swapped.
3. If $E\not\le N$, then $[W:C_W(E)]\ge2=[E:E\cap N]$ by (a); if $E\le N$, the cost is $1$.
4. So the weight does not drop, and $m(G_v)=m(N)$, since $m(N)\le m(G_v)$ trivially.
5. By `hb`, $H_{G_v}\le H_N\le N$. In particular **every** member of $\mathcal C(G_v)$ lies in $N$.

**(d) $m(M)=m(D)$.**
1. Replace a commuting pair $(B,E)$ in $M$ by $((B\cap D)S,(E\cap D)S)$. This pair commutes because $S\le Z(D)$.
2. As in (c), it suffices to show $[S:C_S(Y)]\ge[Y:Y\cap D]$ for every $Y\le M$. The index $[Y:Y\cap D]=|YD/D|$ is $1$, $2$ or $4$.
3. Index 2: $Y$ contains some $y\in M\setminus D\subseteq P\setminus N$. Now $W\le D$ (`safe`) and $W$ centralizes $D\le N$, so $W\le Z(D)$, and since $W$ is elementary, $W\le S$. Then $C_S(y)\cap W=C_W(y)$, so $[S:C_S(Y)]\ge[W:C_W(y)]=2$ by (a).
4. Index 4: $YD=M$ and $D$ centralizes $S$, so $C_S(Y)=C_S(M)=U$, and the index is $\ge4$ by (b).
5. Hence $m(M)\le m(D)\le m(M)$. Applying $f$, $m(N)=m(M)$, so $m(D)=m(M)=m(N)=m(G_v)$.

**(e) Common optimal pairs.**
1. By (d), a pair optimal in $D$ has weight $m(M)=m(N)$, so it is optimal in $M$ and in $N$. Hence $\mathcal C(D)\subseteq\mathcal C(M)\cap\mathcal C(N)$, and the duals agree: $C_M(C)=C_N(C)=A$ and $C_M(A)=C_N(A)=C$.
2. $S\le Z(D)\le K_D=C\le A$.
3. $A$ and $C$ are characteristic in $D$, hence normal in $M$ and in $N$.
4. $K_M,K_N\le C$, because $C$ belongs to both lattices and $K_X$ is the least member.

**(f) The plane decomposition.**
1. Dedekind with `plane` gives $M=M\cap H_MN=H_M(M\cap N)=H_MD$, so $H_M/(H_M\cap D)\simeq M/D\simeq C_2^2$.
2. Apply the replacement of (d) to the optimal pair $(H_M,K_M)$. Since $K_M\le C\le D$, the result is the pair $((H_M\cap D)S,\,K_MS)$, whose weight is at least $m(M)=m(D)$. So it is optimal in $D$, and its first coordinate is $\le A$.
3. But $A\in\mathcal C(M)$ gives $A\le H_M$, so $A\le H_M\cap D\le(H_M\cap D)S\le A$.
4. Therefore
$$H_M\cap D=A,\qquad K_MS=C_D(A)=C,\qquad [H_M:A]=4,\qquad H_M/A\simeq C_2^2,\qquad [D,H_M]\le D\cap H_M=A.$$
5. $f(H_M)=H_N$, because the top is characteristic. So $[H_N:A]=4$, and `middle` gives $[H_N:H_N\cap D]=2$ and $[H_N\cap D:A]=2$, using $A\le H_N$.

*Consistency check:* $S\cap K_M=C_S(H_M)=C_S(H_MD)=U$, using $S\le A\le H_M$ and $K_M=Z(H_M)$. Comparing orders in $|A||C|=|H_M||K_M|$ then gives $2^s=[H_M:A]=4$. So in fact $s=2$ on this branch. This is harmless, and not needed.

**(g) $H_M$ covers $A$ in $\mathcal C(M)$.**
1. Let $X\in\mathcal C(M)$ with $A<X<H_M$. Since $X\cap D\le H_M\cap D=A$, we have $X\not\le D$, and $XD/D$ is a line. So $X\le H_v\le G_v$.
2. $C_M(X)\le C_M(A)=C\le D\le G_v$.
3. So $(X,C_M(X))$ is a pair in $G_v$ of weight $m(M)=m(G_v)$, and is optimal there.
4. By (c), $X\le N$, hence $X\le D$. Contradiction.

**(h) $H_N$ covers $A$ in $\mathcal C(N)$.**
1. For $X\in\{M,N\}$, the interval lemma gives $[C,A]_{\mathcal C(X)}=\mathcal C(D)$, and duality maps $[A,H_X]$ onto $[K_X,C]$.
2. Gradedness gives $\ell(\mathcal C(X))=\ell(\mathcal C(D))+2\,\ell[A,H_X]$.
3. $f$ gives $\ell(\mathcal C(M))=\ell(\mathcal C(N))$, so $\ell[A,H_N]=\ell[A,H_M]=1$ by (g).

From here on only (e)–(h), `middle`, and the quotient types $M/D\simeq C_2^2$, $N/D\simeq C_4$ are used. **None of §§2–4 refers to $r$, $d$, $W$ or $s$.**

## 2. No escaping iterate

This step is identical to O1 §2.

**The iterates.**
- Set $S_0=S$ and $T_0=C=K_MS_0$.
- While $S_{i-1}\le D$, set $S_i=f(S_{i-1})$ and $T_i=C\,f(T_{i-1})$.

**Induction.** Inductively $T_{i-1}=\langle K_M,S_0,\dots,S_{i-1}\rangle\in\mathcal C(D)\subseteq\mathcal C(M)$, so $f(T_{i-1})=\langle K_N,S_1,\dots,S_i\rangle\in\mathcal C(N)$. The join $A\,f(T_{i-1})$ lies in $[A,H_N]_{\mathcal C(N)}$, so by (h) it equals $A$ or $H_N$.
- If $S_i\le D$, the join lies in $D\not\supseteq H_N$, so it equals $A$. Then $T_i\in\mathcal C(N)\cap[C,A]=\mathcal C(D)$, and $T_i=\langle K_M,S_0,\dots,S_i\rangle$ because $K_N\le C$.

**Suppose a first escape $k$ occurs** ($S_k\not\le D$). Then $S_1,\dots,S_{k-1}\le A$, so $AS_k=H_N$.
1. $S_k$ is elementary abelian.
2. There is $e\in S_k\setminus D$.
3. Dedekind gives $H_N\cap D=A(S_k\cap D)$, and $[H_N\cap D:A]=2$. So there is $\ell\in(S_k\cap D)\setminus A$, with $\ell^2=1$; also $\ell\in D$ centralizes $S$.
4. For $1\le j<k$: $[S_{k-j},S_0]=1$ with $S_{k-j},S_0,\dots,S_{j-1}\le D$. Applying $f$ $j$ times gives $[S_k,S_j]=1$.

**The counting contradiction.**
- Let $\mathcal I$ be the set of cosets $xA$ with $x\in D$, $x^2=1$, and $x$ centralizing $S_1,\dots,S_{k-1}$.
- Define two maps $\mathcal I\to N/H_N$:
  - $p(xA)=xH_N$. It identifies $A$ with $\ell A$, and both cosets are in $\mathcal I$, so $|p(\mathcal I)|<|\mathcal I|$.
  - $q(xA)=f(x)H_N$. It is well defined because $f(A)\le f(H_M)=H_N$, and injective because $f^{-1}(H_N)\cap D=H_M\cap D=A$.
- **Claim:** $q(\mathcal I)\subseteq p(\mathcal I)$.
  1. $f(x)$ is an involution centralizing $S_1,\dots,S_k$, since $x$ centralizes $S_0$.
  2. $C_4$ has a unique involution and $e^2=1$, $e\notin D$. So $eD$ is that involution, and $f(x)D\in\{D,eD\}$.
  3. Let $y\in\{f(x),f(x)e\}$ be the choice lying in $D$. Then $y^2=1$, because $f(x)$ commutes with $e$, and $y$ centralizes $S_1,\dots,S_{k-1}$, because $[S_k,S_j]=1$.
  4. So $yA\in\mathcal I$ and $p(yA)=f(x)H_N=q(xA)$, since $e\in H_N$.
- Then $|\mathcal I|=|q(\mathcal I)|\le|p(\mathcal I)|<|\mathcal I|$, a contradiction.

So $S_i\le D$ and $T_i\in\mathcal C(D)$ for all $i$.

## 3. The $F$-chain

1. Put $F_0=A$ and $F_i=A\cap f(F_{i-1})$.
2. Inductively $F_i=C_D(T_i)$: indeed $C_N(T_i)=C_N(C)\cap C_N(f(T_{i-1}))=A\cap f(C_M(T_{i-1}))$, and the duals agree in $D$, $M$, $N$ by (e). So $F_i\in[C,A]=\mathcal C(D)$.
3. The chain is decreasing, by induction.
4. $[F_{i-1}:F_i]=[A\,f(F_{i-1}):A]\in\{1,4\}$ by (h), because $A\,f(F_{i-1})\in[A,H_N]_{\mathcal C(N)}$.
5. Let $n\ge0$ be least with $F_n=F_{n+1}$, and put $B=F_n$. Then $B\le f(B)$ with equal orders, so $f(B)=B$. Also $[A:F_i]=4^i$ for $i\le n$.

## 4. Terminal contradiction

Write $\mathrm{Sq}(X)=\{x^2:x\in X\}$, as a set. Since $D/A\le N/A$, and $t^2\notin D$ when $tD$ generates $N/D\simeq C_4$:
$$|\mathrm{Sq}(D/A)|<|\mathrm{Sq}(N/A)|.\tag{1}$$

**Case $n=0$.**
1. $f(A)=A$, so $M/A\simeq N/A$.
2. By (f), $M/A=(D/A)\times(H_M/A)$, with both factors normal and meeting trivially.
3. The second factor has exponent 2, so $|\mathrm{Sq}(M/A)|=|\mathrm{Sq}(D/A)|$. This contradicts (1).

**Case $n\ge1$.**

*The $D$-chain.* Put $D_0=D$ and $D_i=D\cap f(D_{i-1})$.
1. $D_i\cap A=F_i$. If $f(x)\in A$ with $x\in D_{i-1}$, then $x\in f^{-1}(A)\cap D\le H_M\cap D=A$, so $x\in F_{i-1}$.
2. $[D_{i-1}:D_i]\le[N:D]=4$.
3. Combining, $|D|/4^i\le|D_i|=|F_i|[D_iA:A]\le|D|/4^i$. So $D_iA=D$ and $|D_i|=|D|/4^i$ for $i\le n$.

*The map $g$.* Define $g:D_{n-1}\to N/A$ by $x\mapsto f(x)A$.
- Its kernel is $f^{-1}(A\cap f(F_{n-1}))=f^{-1}(F_n)=B$.
- Its image has order $|D_{n-1}|/|B|=4[D:A]=[N:A]$, so $g$ is onto.

*Factorization.* $D_{n-1}=D_nF_{n-1}$ as a set, with $D_n\cap F_{n-1}=B$; this follows by counting.

*The key inclusions.* Membership is described by inverse iterates:
- $a\in F_i$ iff $f^{-j}(a)\in A$ for $0\le j\le i$;
- $x\in D_i$ iff $f^{-j}(x)\in D$ for $0\le j\le i$.

Take $x\in D_n$ and $z\in F_{n-1}$. The iterates $z_j=f^{-j}(z)$ lie in $A$ for $j<n$, and $z_n\in f^{-1}(A)\le H_M$. Since $[D,H_M]\le A$ and $H_M/A$ has exponent 2,
$$[x,z]\in B,\qquad z^2\in B.\tag{2}$$

*Conclusion.*
1. Modulo $B=\ker g$, (2) gives $(xz)^2\equiv x^2$.
2. So $\mathrm{Sq}(N/A)\subseteq\mathrm{Sq}(g(D_n))$.
3. But $g(D_n)\simeq D_n/B=D_n/(D_n\cap A)\simeq D_nA/A=D/A$.
4. This contradicts (1).

## 5. Citation audit

- **Used:** `safe` ($W\le D$), `Rank 1 1`, `hb`, `plane`, `hs`, `middle`, F8, F10, F11, F15.
- **Not used:** `h : O5.escaping`, `c.minimal`, `c.moving` (the plane hypothesis implies it), any `level`/`chain` data, and anything on the CONTEXT.md do-not-cite lists. In particular no order bounds and no rank-two operator argument (O1 §5) are used.
- `hs` is used only in (b), for the plane gain $[S:U]\ge4$. Without it, (d) would fail on the plane coordinate. This is the only place where O5 differs substantively from O1, which got the plane gain from $[W:R]=4$.

## 6. GAP screen

`leaf_O5d_2_check.g` (output in `leaf_O5d_2_check.out`; GAP 4.16.1, `-q -b`, timeout 580 s) screens the rank-one-specific steps (a)–(f) on nonabelian SmallGroups. It tests the local implications, not the full conjunction.

- **T1:** the pairwise replacement inequality of (d), under the per-pair gain hypotheses $[S:C_S(Y)]\ge[Y:Y\cap D]$. Pairs are taken over all $(B,C_M(B))$ with $B$ a class representative, for all normal $D\trianglelefteq M$ with $M/D\simeq C_2^2$.
- **T2:** global hypotheses "every $x\in M\setminus D$ acts nontrivially on $S$" and "$[S:C_S(M)]\ge4$". The test checks that these give $m(M)=m(D)$, and that when $H_MD=M$ they give $H_M\cap D=H_D$ and $K_D=K_MS$.
- **T3:** the index-two version of (c): $[G:N]=2$ and $\Omega_1Z(N)\not\le Z(G)$ give $m(G)=m(N)$.

Cumulative results:

| through order | T1 tests (cost > 1) | T1 fails | T2 tests (plane) | T2 fails | T3 tests | T3 fails |
|---|---|---|---|---|---|---|
| 16 | 0 (0) | 0 | 0 (0) | 0 | 7 | 0 |
| 32 | 1298 (1147) | 0 | 7 (7) | 0 | 50 | 0 |

Order 64 did not finish within the 580 s cap (`ConjugacyClassesSubgroups` over all 267 groups). The order-32 runs are nonvacuous for all three tests. The rank-independent parts of §§2–4 were screened on orders 16, 32 and 64 by `L3/leaf_O1_tests.g`, with 0, 32 and 264 markings, 224 escapes, and 712 positive chains.

## 7. Consequences for the tree and for Lean

- **`leaf_O5d_2` is CLOSED.** So are **`leaf_O5d_1`** (the same proof; `h` unused), O5c and O5b (whose sorries are CLOSED-VERIFIED anyway), and `leaf_O5` itself.
- **Recommended encoding.** Prove a single lemma
  `O5_uniform (w) (c : w.Branch 1 1) (hb) (plane) (hs) (middle) : False`
  and close every O5 leaf by `O5_uniform w c hb plane hs middle`.
  - Better still, factor §§2–4 out of the O1 encoding (also still `sorry`) as a lemma taking (e)–(h), `middle` and the quotient types as hypotheses. Both O1 and O5 then only differ in §1, where (a)–(d) have rank-specific constants 4 versus 2 and the plane gain comes from $W$ versus `hs`.
- **Lean debt this creates (non-math):**
  - F15: the CD lattice, interval lemma, gradedness and duality.
  - Product-of-subgroup counting.
  - The $\mathrm{Sq}$-cardinality invariance under isomorphism.
  - Inverse-iterate membership for $F_i$ and $D_i$.

# MO 163306, round 12 NO (draft 2): a consolidated chain to $|P|\ge 8192$, and the order-8192 frontier

**What this draft claims (partial disproof; no witness, no full disproof).**
Let $P$ be a finite 2-group with normal subgroups $M\simeq N$, $P/M\simeq C_4$ and $P/N\simeq C_2^2$. If the three subgroups $G_v$ strictly between $N$ and $P$ are pairwise isomorphic, call $P$ a *witness*.

1. **Part I.** Every witness has $|P|\ge 8192$ (Theorem 30). The chain is written as one numbered sequence. Its scope is stated honestly in §0.2:
   - Some steps are re-proved here in full. These include every step flagged by the r11 audit and every step flagged in `review_1.md` (issues 3–7).
   - Three blocks are **imported** with exact line ranges and the accepted audit that checked them: r9 §5 (Lemmas 13–15), r10 Theorem 8 parts A–D, and r11 Lemmas 9–10.

   So Part I is a *conditional* consolidation. It is not a fully self-contained proof.
2. **Part II.** Order 8192 is now the least possible order, so every least-witness result applies there. A witness of order 8192 falls into one of five classes O1–O5 (§9). This draft proves new restrictions in these classes:
   - **Rank two (corrected and strengthened, Proposition 33).** At order 8192, $d(N')=2$ forces all of the following: $|N'|=16$, $N'\simeq M'\simeq C_4\times C_4$, $|J|=2$, $M'/J\simeq C_4\times C_2$, and $D/N'$ **non-elementary**. Every other row has $d(N')\ge 3$.
   - **Order-free structure.**
     - Lemma 31: with exterior involutions, $C_4^2\times C_2^2$ forces the plane with $S=O$.
     - Lemma 32: with exterior involutions, $C_8\times C_2^3$ forces the plane, $D/H\simeq C_8\times C_2$ and $H/J\simeq C_2^2$.
     - Lemma 32a: $|F/J|=2^{\dim S}$ when $B\cap D=F$.
   - **Retracted from draft 1.** The transfer of r11 Lemma 6 ($E_0$) to O3 is false (§9, Remark 9.1). The claim "O2c/O3b allow $d(F)=2$" is false (Proposition 33).

Paths are relative to `research/mo-163306/aletheia`. "rK L$n$" means Lemma $n$ of `rK_no/draft_2.md`.

---

# Part I. The chain to $|P|\ge8192$

## 0. Conventions, external inputs, imported texts

### 0.1 Conventions

- $[a,b]=a^{-1}b^{-1}ab$ and $a^b=b^{-1}ab$.
- $\Phi$ is the Frattini subgroup. For a finite 2-group, $\Phi(Y)=\langle y^2\rangle$.
- $d(Y)=\dim Y/\Phi(Y)$.
- $R(Y)=[Y',Y]\Phi(Y')$ and $E_0(Y)=\{u\in Y:u^2\in Y'\}$.
- Vector spaces are over $\mathbb F_2$. For an abelian group $Y$ we write $Y[2]=\{y:2y=0\}$.

### 0.2 External inputs (accepted earlier; not re-proved)

| tag | statement used |
|---|---|
| (B1) r1 Lemma A | an element $x\notin M\Phi(P)$ has $x^2\notin M$; equivalently, an involution of $P$ outside $N$ has even $C_4$-coordinate in $P/D\simeq C_4\times V$. |
| (B2) r2 L10 | descent by a common isomorphism-invariant subgroup (restated as Lemma 2(a)). |
| (B3) r4 review, further theorem | no witness has kernels of class $\le2$ with elementary abelian derived group. |
| (B4) r5 Thm 8, r5 review A | $M'$ is not cyclic, and $J=M'\cap N'\ne1$. |
| (B5) r6 review | $\lvert M'\rvert=\lvert N'\rvert\ge16$. |
| (B6) r8 Thm 21 | every witness has class $\ge3$. |
| (B7) r8 Cor 28 + review issue 1 | $d(M')=2$ forces $\lvert P\rvert\ge8192$, $[M':J]\ge8$, and noncyclic $\Phi(M')$, $\Phi(N')$. |
| (B8) r8 Lemma 1 | if $A\trianglelefteq G$ is abelian and $G/A=\langle gA\rangle$ is cyclic, then $G'=[A,g]$. |
| (B9) c1 H4.4 | the kernels have class $\ge3$. |

**Imported texts** (cited by line range, **not** re-proved here; each was re-derived in the named review):

| tag | text | used for | checked in |
|---|---|---|---|
| (I1) | r9 §5, Lemmas 13–15, lines 278–436 | Theorem 12: $\lvert N/F\rvert=32$ is impossible when $F$ is elementary or $\lvert F\rvert=32$ | r9 review_2; `review_1.md` audit 12–14 |
| (I2) | r10 Thm 8, lines 189–372 | Theorem 14: $C_8\times C_2^3$ at order 4096 | r10 review_2; grok audit; `review_1.md` audit 12–14 |
| (I3) | r11 L9–L10, lines 175–227 | Lemma 22: the short case | r11 review_2; grok audit; `review_1.md` audit 15–25 |

All other steps are proved below. For the r11 §5 steps, the arguments are restated from the accepted text with the gaps filled.

**Not used:** anything in the do-not-cite lists of `CONTEXT.md`. In particular, this draft does not use H4.3, H1.4, c3 H8.4, c3 C8, lift-independence of raw $b_v$, r10 Cor 7a(c), r10 review §V as a black box, or "complementary planes lift to cyclic kernels".

## 1. Basic reductions and identities

**Notation (Case 2).**
- $D=M\cap N$ and $V=M/D=P/N\simeq C_2^2$.
- $N=D\langle t\rangle$ with $N/D=\langle tD\rangle\simeq C_4$.
- $G_v$ is the preimage of $\langle v\rangle$, for $0\ne v\in V$.
- $H=M'$, $F=N'$, $J=H\cap F$, $X=P'$, $X_0=HF$.
- $A=\Phi(M)$, $B=\Phi(N)$, $L_\Phi=\Phi(P)$.
- $C_v=G_v'$, $K=R(N)$, $K_M=R(M)$.

Since $M/D$ and $N/D$ are abelian, $H,F\le D$ and $D'\le H\cap F=J$.

### Lemma 1 (Case 1 is impossible; r1 Thm 4)

$P=MN$, $P/D\simeq C_4\times V$, and $d(P)\ge3$.

**Proof.** Suppose $MN\ne P$. Then $K:=MN$ is one of the $G_i$, and $N/D$, $M/D$ have order 2.

Let $\pi$ denote the element-order multiset. Then $\pi(K)=\pi(G)$ for the other overgroups $G$. Subtracting $N$ gives $\pi(K\setminus N)=\pi(G\setminus N)$. Since $M\simeq N$ and $D$ is common, $\pi(M\setminus D)=\pi(N\setminus D)$.

Let $x\in G\setminus N$ have least order $n$. Then $x^2\in N\setminus D$ has order $n/2$. So some element of $M\setminus D\subseteq K\setminus N$ has order $n/2$, and hence so does some element of $G\setminus N$. This contradicts minimality. $\square$

### Lemma 2 (descent, exterior involutions)

(a) Let $1\ne Z\le D$ be the value of one isomorphism-invariant subgroup rule on both $M$ and $N$, and also of one (possibly different) rule on all three $G_v$. Then $P/Z$ is a witness. In particular a least witness admits no such $Z$.

(b) Consider a witness of least order, or of least order subject to $d(N)\le b$. Then every $G_v\setminus N$ contains an involution $g_v$.

(c) We may write $g_v=m_vt^{2\epsilon_v}$ with $m_v\in M$ and $\epsilon_v\in\{0,1\}$.

**Proof.**

(a) $Z$ is characteristic in $N\trianglelefteq P$, hence normal in $P$. The isomorphisms $M\to N$ and $G_v\to G_w$ map $Z$ to $Z$. The quotients $P/M$ and $P/N$ are unchanged.

(b) Suppose $G_v\setminus N$ has no involution. Equal involution counts after subtracting $N$ then show that no $G_w\setminus N$ has one. By (B1) and $M\simeq N$, all involutions then lie in $D$. So $\Omega_1(M)=\Omega_1(N)=\Omega_1(G_v)=\Omega_1(D)\ne1$, and (a) applies. Passing to a quotient does not raise $d(N)$.

(c) The $C_4$-coordinate of $g_v$ is even by (B1). $\square$

### Lemma 3 (identities)

(a) In every group, $(hf)^2=h^2f^2[f,h]^f$.

(b) In every group:
- $[a^2,b]=[a,b]^a[a,b]$;
- if $c=[a,b]$ commutes with $a$ modulo nothing (exactly), then $[a^2,b]=c^2[c,a]$.

(c) Let $N$ have index 2 in $G$, and let $g\in G\setminus N$ with $g^2\in\Phi(N)$. Then $\Phi(N)[N,g]$ is a normal subgroup of $G$, and $\Phi(G)=\Phi(N)[N,g]$, where $[N,g]=\langle[n,g]:n\in N\rangle$.

(d) If $P/N\simeq C_2^2$, then $\Phi(P)=\prod_v\Phi(G_v)$.

(e) In (c), suppose $g^2=1$. Then $G'=N'[N,g]$ and $R(G)=[G',N]\Phi(G')$.

(f) Let $H\trianglelefteq M$ be abelian with $[H,M]\le Z(M)$. Then:
- $(h,m)\mapsto[h,m]$ is a homomorphism in each variable;
- for every $m\in M$, $\ker(h\mapsto[h,m])=C_H(m)\supseteq C_H(M)$;
- $[H,M]=\prod_{s\in S}[H,s]$ for every generating set $S$ of $M$.

**Proof.**

(a) Expand the right side:
$$h^2f^2\cdot f^{-1}(f^{-1}h^{-1}fh)f=h\,h\,f\,h^{-1}\cdot h^{-1}\ldots$$
More directly,
$$h^2f^2[f,h]^f=h^2f^2f^{-1}f^{-1}h^{-1}fhf=h(hf)\,\cdots$$
Expanding letter by letter, $h^2f^2f^{-2}h^{-1}fhf=hfhf=(hf)^2$.

(b) This is direct expansion. For the second statement: $[a,b]^a=c[c,a]$, and $c$ commutes with $[c,a]$.

(c) **Normality.** $\Phi(N)$ is characteristic in $N$, hence normal in $G$. On $\bar N=N/\Phi(N)$, the subgroup $N$ acts trivially and $g$ acts linearly. The image of $\Phi(N)[N,g]$ is $(g-1)\bar N$, which is a $g$-stable subspace. So its preimage $\Phi(N)[N,g]$ is a normal subgroup.

**$\supseteq$.** Put $Z=\Phi(N)[N,g]$. In $G/Z$, the image of $N$ is elementary abelian and centralized by $g$, and $g^2\in Z$. So $G/Z$ is abelian and generated by involutions, hence elementary. Therefore $\Phi(G)\le Z$.

**$\subseteq$.** $\Phi(N)=\langle n^2\rangle\le\Phi(G)$, and $[N,g]\le G'\le\Phi(G)$.

This corrects the direction error of draft 1 (review issue 7). The hypothesis used is $g^2\in\Phi(N)$, not $g^2=1$.

(d) Each $x\in P$ lies in some $G_v$. So $x^2\in\prod\Phi(G_v)$, and $P/\prod\Phi(G_v)$ is elementary.

(e) $G'=N'[N,g]$ by expansion: $[ng^i,n'g^j]$ lies in $N'[N,g]$, and $N'[N,g]$ is normal by the argument of (c) applied to $N/N'$.

Now work modulo $Z_1=[G',N]\Phi(G')$. Conjugation by $g$ changes each $n\in N$ by $c_n=[n,g]\in G'$, and $G'$ commutes with $N$ modulo $Z_1$. Therefore $[n_1,n_2]^g\equiv[n_1,n_2]$.

Also $g$ inverts $c=[n,g]$ when $g^2=1$: indeed $c^g=gn^{-1}gn=c^{-1}$. So $[c,g]=c^{-2}\in\Phi(G')$.

Hence $g$ centralizes $G'/Z_1$, which gives $[G',G]\le Z_1$. The reverse inclusion $Z_1\le R(G)$ is clear.

(f) We have $[h_1h_2,m]=[h_1,m]^{h_2}[h_2,m]$ and $[h,m_1m_2]=[h,m_2][h,m_1]^{m_2}$, and all the conjugations are trivial. The kernel statement is the definition of $C_H(m)$, and it contains $C_H(M)$.

For the product formula: $\prod_s[H,s]$ is a subgroup, since its factors are central. It contains $[H,m]$ for every word $m$ in $S$, by the second expansion. $\square$

**GAP.**

| check | file | scope | cases | failures |
|---|---|---|---|---|
| (a) | `sanity.out` C1 | orders 16 and 32 | 55,808 pairs | 0 (it is universal) |
| (b) | `sanity.out` C2 | orders 16 and 32 | 55,808 pairs | 0 |
| (c) | `verify_2.out` V1 | **every** exterior $g$ with $g^2\in\Phi(N)$, over all groups of orders 8–32, abelian groups included | 4,908 | 0 |
| (c) | `verify_2.out` V1 | order 64, at most 4 such $g$ per pair $(G,N)$ | 8,940 | 0 |
| (c), normality | `verify_2.out` V1b | orders 8–32 | 386 | 0 |
| (c), control | `sanity.out` C3 | exterior $g$ without the hypothesis | 727 | 188 mismatches; some hypothesis on $g$ is needed |
| (d) | `sanity.out` C4 | orders 16–64 | 5,751 | 0 |
| (f) | `verify_2.out` V2 | **every** $m\in M$, with the explicit inclusion $C_H(M)\subseteq\ker\phi_m$, homomorphy and the generator product; every abelian normal $H$ with $[H,M]\le Z(M)$, orders 16 and 32 | 48,149 | 0 |

### Theorem 4 (r9 Thm 2): $\dim L_\Phi/B\ge2$

**Proof.**

**The index is at least 2.** We have $|A|=|B|$ and $A\le D$. Also $t^2\in B\setminus D$, so $L_\Phi\ne B$ and $[L_\Phi:B]\ge2$. It remains to exclude $[L_\Phi:B]=2$.

**Setup.** Take a least witness with $[L_\Phi:B]=2$. Then $L_\Phi\cap D=A$, $L_\Phi=A\langle t^2\rangle$ and $X\le A$. Put $U(Y)=\Phi(\Phi(Y))[\Phi(Y),Y]$ and $W_0=U(M)$.

**The action modulo $W_0$.** Modulo $W_0$, the subgroup $A$ is central elementary in $M$. Since $[M,t]\le X\le A$, the element $t$ changes each element of $M$ by a factor in $A$. Hence $t$ fixes every square in $M$, so it fixes $A$ pointwise. It follows that $t^2$ fixes $M$, because the change is $[m,t]^t[m,t]\in A^2\le W_0$.

So $[L_\Phi,P]\le W_0$, and $U(P)=W_0\langle t^4\rangle$.

**Case $t^4\in W_0$.** Then $U(P)=W_0$. Since $U$ is monotone and $|U(N)|=|W_0|$, we get $U(N)=U(G_v)=W_0$.
- If $W_0\ne1$, Lemma 2(a) applies, and descent keeps $[L_\Phi:B]=2$.
- If $W_0=1$, then $P$ has class $\le2$, contrary to (B6).

**Case $t^4\notin W_0$.** Then every element of $L_\Phi\setminus A$ squares to $t^4\not\equiv1$. So
$$\Omega_1(L_\Phi)=\Omega_1(A)=\Omega_1(B)=\Omega_1(\Phi(G_v))\ne1,$$
which is again a descent (Lemma 2(a)). $\square$

### Lemma 5 (the action on $W=N/B$; r9 L3, Prop 3a)

**Hypothesis:** exterior involutions $g_v$ exist (Lemma 2(b)).

Put $W=N/B$, $E=DB/B$, $\delta_v=\sigma_v-1$ on $W$, $I_v=\delta_vW$, $S=\sum_v\delta_vE$ and $L=L_\Phi/B$.

(i) $E$ is a hyperplane of $W$, $I_v=\Phi(G_v)/B$, $\sum_vI_v=L$, and $S=HB/B=AB/B\ne0$.

(ii) The maps $\delta_v$ have the following properties:
- they commute and satisfy $\delta_v^2=0$;
- $\delta_{x+y}=\delta_x+\delta_y+\delta_x\delta_y$;
- they have equal positive rank $r$;
- their images lie in $E$.

Moreover $\dim L\ge2$.

(iii) $\dim L=1+\operatorname{rank}(\tau-1\mid M/A)$ and $\dim S=1+\operatorname{rank}((\tau-1)\mid D/A)$, where $\tau$ denotes conjugation by $t$.

(iv) The action of $V$ on $E$ is faithful.

**Proof.**

(i) Apply Lemma 3(c) with $g=g_v$; here $g_v^2=1\in B$. This gives $\Phi(G_v)=B[N,g_v]$, so $I_v=\Phi(G_v)/B$. Then Lemma 3(d) gives $\sum_v I_v=L$.

$E$ is a hyperplane because $B$ maps onto the order-two subgroup of $N/D$.

For $S$: choose $u_v\in\{g_v,g_vt^{-2}\}\cap M$ (Lemma 2(c)). Modulo the preimage $\tilde S$ of $S$, the subgroup $D$ centralizes $M$. Since $u_v^2\in B$, the lifts square into $\tilde S$. The product of two basis lifts differs from the third lift by an element of $D$ squaring into $\tilde S$. So $M/\tilde S\cap M$ is elementary, giving $A\le\tilde S$, that is, $AB/B\le S$.

Conversely $S$ is spanned by commutators $[d,g_v]B$, and $[d,g_v]\in[D,M][D,t^2]$. Here $[D,t^2]\le B$, so
$$S\le HB/B\le AB/B.$$

Finally, if $S=0$ then $A\le B$, so $A=B$ by orders. But $t^2\in B\setminus A$ (since $A\le D$), a contradiction.

(ii) $V$ is elementary abelian and acts trivially on $W/E\simeq N/D$ modulo $B$. Equal ranks follow from (i), since $G_v\simeq G_w$ and $B$ is common, so $|\Phi(G_v)|$ is constant. Finally $\dim L\ge2$ is Theorem 4.

(iii) This is r9 Prop 3a, as audited in `review_1.md` (1–7). The shifted lifts give $t^4\in X\Phi(D)\cap AF$: either one squares an exterior involution relative to $D$, or the product of the three lifts lies in $D$. Then $\Phi(P)\cap D=XA$ and $AB\cap D=AF$. The two ranks follow by comparing indices.

(iv) Suppose $\delta_vE=0$. Since $W=\langle tB\rangle+E$, we get $r=1$.

Commuting rank-one square-zero maps preserve each other's image lines and kernels, so $\delta_x\delta_y=0$ and the maps add. If the three image lines coincide, then $\dim L=1$, contrary to (ii). Otherwise two independent lines occur, and $\delta_x+\delta_y$ of rank one forces a common kernel. That kernel contains $E$ (it is $\ker\delta_v$), so it equals $E$. Then $S=0$, contrary to (i). $\square$

### Lemma 6 (module classification in dimensions $\le5$; r9 L4, r11 L2)

Let $p=\delta_x$ and $q=\delta_y$ satisfy Lemma 5(ii), with $S\ne0$ and $\dim L\ge2$.

(i) $\dim W\ge4$.

(ii) If $\dim W=4$, the action is one of the following.
- **Plane:** $L=S$ is a pointwise-fixed plane, with either $r=1$ and a common kernel, or $r=2$ and every $I_v=S$.
- **Regular:** $r=2$, $\dim L=3$, $\dim S=1$, with a basis $(tB,a,b,h)$ such that $\delta_xt=a$, $\delta_yt=b$, $\delta_xb=\delta_ya=h$, and $\delta_xa=\delta_yb=0$.

(iii) If $\dim W=5$, the profile $[r,\dim L,\dim S,\operatorname{rank}pq]$ is one of the following.

| profile | row | description |
|---|---|---|
| $[1,2,2,0]$ | row 6 | |
| $[2,2,2,0]$ | rows 1–5 | |
| $[2,3,2,0]$ | row 8 | $L$ is fixed and exactly one $I_v=S$ |
| $[2,3,1,1]$ | row 7 | the regular basis plus a fixed vector $c\in E$ |
| $[2,3,3,1]$ | row 9 | $S=L$ |

The profile $[1,1,1,0]$ satisfies every hypothesis except $\dim L\ge2$. It occurs in dimensions 3, 4 and 5 (`sanity.out` C8). **It is removed only by Theorem 4.**

**Proof.**

**Case $pq\ne0$.** Pick $w$ with $pqw\ne0$. Then $w,pw,qw,pqw$ are independent, since $p,q$ are commuting and square-zero. Both ranks are exhausted on this regular four-space. An extra vector $c$ has $pc,qc$ in the span, and commutativity forces equal coefficients, so $c$ can be adjusted to be fixed.

Now $E$ contains all images. If $w\notin E$, the vectors $pw$, $qw$ and $pqw$ lie in $E$, and we get rows 7 and 9 according to whether $E$ contains a non-fixed vector of the four-space. In dimension 4 this gives the regular case.

**Case $pq=0$, $r=1$.** The maps add. Distinct image lines and a rank-one sum force a common kernel functional $\varphi$. If $\varphi$ vanished on $E$, then $S=0$. So $\varphi|_E\ne0$, $\dim L=2$ and $S=L$; this needs $\dim W\ge4$. Equal image lines give $\dim L=1$.

**Case $pq=0$, $r=2$.** If $\dim L=2$, then $L=I_v$ for all $v$. The map $v\mapsto\delta_v(tB)+S$ is linear into $L/S$; if $S\ne L$, its kernel is a nonzero $v$ with $I_v=\delta_vE\le S$, forcing $S=L$. If $\dim L=3$, this requires $\dim W\ge5$, and gives row 8.

**Dimension $\le3$.** Only $[1,1,1,0]$ and $[1,2,0,0]$ satisfy the hypotheses with $S\ne0$ dropped, and both are excluded.

**GAP C8** (`sanity.out`; independently reproduced by `verify_1.g`): complete enumeration up to conjugacy in dimensions 2–5.

| dimension | configurations |
|---|---|
| 2 | 0 |
| 3 | 8 |
| 4 | 78 |
| 5 | 706 |

There are **zero** violations of (ii) and (iii). The only extra profiles are $[1,1,1,0]$ and $[1,2,0,0]$. $\square$

### Corollary 7 (r9 Cor 5)

$d(N)\ge4$ and $|N/F|\ge32$, so $|P|\ge2048$.

If $|P|=2048$, then $|F|=16$, $d(F)\ge3$, $N/F\simeq C_4\times C_2^3$, $D/F\simeq C_2^3$ and $B\cap D=F$.

**Proof.**
- $d(N)\ge4$: apply Lemma 2(b) with $b=3$, then Lemma 6(i).
- The rest: the rank of $N/F$ is $d(N)\ge4$ and its exponent is $\ge4$, so $|N/F|\ge32$. Together with $|F|\ge16$ (B5) this gives $|P|\ge2048$.
- The abelianization type and $D/F$ are read off from `part2.out` (a).
- $d(F)\ge3$ follows from (B4) and (B7). $\square$

## 2. Order 2048 (r9 Thm 12)

**Standing hypotheses.** $|P|=2048$. Lemmas 2–7 apply.

**Basic identifications.**
- $D/F\to E$ is an isomorphism, so $HF/F\simeq S$, $X/F\simeq L$ and $C_v/F\simeq I_v$.
- Let $\beta:W\times W\to F/K$ be commutation, and $q(dF)=d^2K$ for $d\in D$.

By Lemma 3(e),
$$R(G_v)/K=\langle\beta(I_v,W),\,q(I_v)\rangle.\tag{1}$$
Moreover $K\ne1$ by (B3) and (B9), and $m:=\dim F/K\le3$.

**Choice of $d$ and $f$ (plane case).** Choose $d\in D\setminus HF$, so $D=\langle d,H,F\rangle$. Then
$$v\mapsto h_v:=[d,m_v]J$$
is an isomorphism $V\to H/J$; it is $\delta_v(dF)$ on the plane. Put $f=[d,t]$.

### Lemma 8 (r9 L7: the plane)

In the plane:
- $X=HF$, $H/J\simeq F/J\simeq C_2^2$ and $|J|=4$;
- $T:=A\cap F$ has $T/J\simeq C_2$, $T=JK$ and $K_M\le J$;
- $[H,P],[F,M]\le J$ and $\Phi(D)\le T$.

**Proof.**

**The first items.** $L=S$ gives $X=HF$, $H/J\simeq S$ and $[H,P]\le J$.

**The operator $\tau-1$.** On $M/H$, the operator $\tau-1$ kills the unique nonidentity square and has elementary image. Its image on $D/H$ is $FH/H$, because $D'\le J$. So $F/J$ is elementary of order 4.

**The kernel.** On $D/H$ (order 8), the kernel of $\tau-1$ is the line $A/H$. The restriction of $\tau-1$ to the stable plane $FH/H$ has a nonzero kernel, which is therefore $A/H$, and it has the same image. That image is $KH/H$, so $T=JK$.

**The remaining items.** $\Phi(D)\le A\cap F$ follows from Lemma 5(i) and $D/F$ being elementary. $\square$

### Lemma 9 (r9 L8: the plane with $r=2$ is impossible; corrected per review issue 4)

**Proof.**

**Step 0: centrality modulo $C$.** Put $C=J\cap K$, so $|C|=|K|/2$.

- *If $|K|=4$:* $J/C$ and $K/C$ are normal lines, so $T/C$ is central elementary in $P/C$.
- *If $|K|=2$:* $K\cap J=1$, $\Phi(F)\le K\cap J=1$, and $F$, $H$ are elementary. Moreover $[J,N]=[F,D]=1$.

  The commutators of $H$ with $d$ and $t$ span $JK/K$ in $F/K$. They are fixed by $M$: conjugation changes $h$ by a factor of $J$ and changes $d,t$ by factors of $X=HF$, which centralizes $H$ and $J$.

  Hence $J$ and $T$ are central elementary. Put $C=1$ in this case.

**Claim.** For any normal $C\le J$ with $T/C$ central elementary, $r=2$ implies
$$K_M\le\Phi(H)C.\tag{2}$$

*Working quotient.* Work modulo $C\Phi(H)$.
- $[H,P],[F,P]\le T$, so $X$ is abelian there and $H$ has exponent 2.
- The identity $1=[d^2,u]=[d,u]^2[[d,u],d]$ (Lemma 3(b), using $d^2\in T$ central) gives $[[d,u],d]=1$. Since the $[d,u]$ span $H/J$, we get $[H,d]=1$.
- Similarly $1=[d^2,t]$ gives $[f,d]=f^{-2}$.

*Adjusted lifts.* In the original group, choose lifts $x,y\in M$ of a basis of $V$ with $[t,x],[t,y]\in HT$. This is possible: $u\mapsto[t,u]HT$ is a homomorphism $M\to X/HT$ onto a line, and it is nonzero on $d$, so multiplying by $d$ adjusts.

Put $x_v=x,y,xy$. Then $g_v\equiv x_vd^{\kappa_v}\pmod{X\langle t^2\rangle}$ for bits $\kappa_v$. Consequently:
- $[t,g_v]\equiv f^{\kappa_v}\pmod{HT}$;
- $[d,g_v]\in HT$.

*Definitions.* Modulo $C\Phi(H)$ define
$$b_v:H/J\to T/C\Phi(H),\quad hJ\mapsto[h,x_v];\qquad p_v=[f,x_v].$$

**Both $b_v$ and $p_v$ are additive in $v$**, because $x_{x+y}=x_xx_y$ and the values are central. This additivity is exactly what the adjusted lifts buy. Since $[H,d]=1$, $b_v$ also describes commutation with $g_v$ on $H$.

*Inversion identities.*
- The element $[d,g_v]$ represents $h_v$ and is inverted by $g_v$. Since $HT$ has exponent $\le2$ here, $b_v(h_v)=0$.
- Write $[t,g_v]=hf^{\kappa_v}z$ with $h\in H$ and $z\in T$. Here $hJ$ is independent of $h_v$, since $r=2$: $hJ$ and $h_v$ correspond to $\delta_v(tB)$ and $\delta_v(dB)$. Inversion of $[t,g_v]$ by $g_v$, together with $[f,g_v]=[f,x_v][f,d]^{\kappa_v}$ and $[f,d]=f^{-2}$, gives
$$b_v(hJ)=p_v^{\kappa_v}.$$

So $b_v=\ell_v\otimes c_v$ with $c_v=\kappa_vp_v$, where $\ell_v$ is the nonzero functional killing $h_v$. The three $\ell_v$ are the three nonzero functionals on the plane $H/J$, so $\ell_x+\ell_y=\ell_{x+y}$.

*The tensor step.* Additivity of $b$ gives
$$\ell_x\otimes c_x+\ell_y\otimes c_y=(\ell_x+\ell_y)\otimes c_{x+y}.$$
Evaluating on the dual basis gives $c_x=c_{x+y}=c_y=:c$.

If $c\ne0$, then every $\kappa_v=1$ and $p_x=p_y=p_{x+y}$. Additivity of $p$ then gives $p_x=0$, a contradiction. Hence $c=0$ and every $b_v=0$.

Together with $[H,d]=1$ and $[H,X]=1$, this gives $[H,M]\le C\Phi(H)$, which is (2).

**Without additivity of $p$, the step fails.** Take $\kappa_v=1$ and $p_v=c\ne0$ for all $v$. This is the scalar exception of the review.

`verify_2.out` V3 enumerates all data with target dimension 1–3:

| check | cases | outcome |
|---|---|---|
| additive $p$ | 32 + 128 + 512 | 0 failures |
| control, $p$ not additive | | $2^k-1$ exceptions, exactly the scalar ones |

**Conclusion.**
- *If $|K|=2$:* (2) with $C=1$ gives $K_M\le\Phi(H)=1$, which is impossible.
- *If $|K|=4$:* $K_M=J$ by orders. Then (2) gives $J\le\Phi(H)C$, so $\Phi(H)\not\le C$. Since $|\Phi(H)|\le2$ (because $\Phi(H)\le J$ and $H/\Phi(H)$ maps onto $H/J$ of order 4 with $|H|=16$; r9 Cor 5), we get $J=C\Phi(H)$, generated by two normal lines. So:
  - $J$ is central elementary in $P$;
  - $[H,X]=1$, so $H$, $F$ and $X=HF$ are abelian;
  - by transport from $K_M=J$, $K$ is elementary and centralized by $N$;
  - $M$ fixes $[F,N]$ and $\Phi(F)$ pointwise, since it changes $F$ by central involutions in $J$ and changes $N$ by elements of $X$, which centralize $F$.

  Hence $T=JK$ is central elementary. Applying (2) with $C=1$ gives $J\le\Phi(H)$, contradicting $|\Phi(H)|\le2<4=|J|$. $\square$

### Lemma 9′ (r9 L9: the plane with $r=1$ is impossible)

**Proof.** Replace $t$ by $td$ if necessary, so that $V$ fixes $tF$; the common kernel functional is nonzero on $dF$.

**Case $|K|=4$.** Then $K_M=J$.
- Every nonzero scalar form on $M$, i.e. a functional on $H/J$ composed with commutation, kills $F$ against $M$. It therefore has a nonzero radical on the four-space $M/A$, and so has rank 2.
- By transport, all nonzero scalar forms on $W$ have rank 2. One of them, from $F/T$, has radical $S$.
- Two independent rank-two forms on a four-space whose sum also has rank 2 have radicals meeting in exactly a line. So exactly one nonzero $h\in S$ has $\beta(h,W)=0$.
- For $h=\delta_v(dB)$, we have $q(h)=\beta(dB,h)$. To see this, expand $(d^{u_v})^2=(d[d,u_v])^2$ modulo $K$, using that $d^2K$ is fixed.

By (1), $R(G_v)=K$ exactly on the radical line, and $R(G_v)$ is larger on the other two lines. This contradicts equal orders.

**Case $|K|=2$.** As in Step 0, $H$ and $F$ are elementary, and $J$ and $T$ are central. The square identity gives $[H,d]=1$, so $D$ is abelian.

- All scalar forms on $W$ vanish on $E\times E$. By transport, they vanish on a common hyperplane $Y\le M/A$.
- That hyperplane contains the common radical $FA/A$ of the two forms on $H/J$, and it projects onto $V$.
- Hence $[f,M]\le K_M$.
- But modulo $K$, $[f,u_v]\equiv[[d,u_v],t]$. These span $JK/K$, which has dimension 2 after removing the $fK$ direction, whereas $|K_M|=2$. Contradiction. $\square$

### Lemma 10 (r9 L10–L11: the regular action is impossible)

**Proof.**

**The forms.**
- Here $X=D$, $[H:J]=[F:J]=2$, $A=HF$ and $\Phi(D)\le J$.
- The scalar form from $H/J$ on $M/A$ is nondegenerate: $D/A$ is an isotropic plane paired nonsingularly with the basis lifts, by the regular relations. So by transport, some scalar form on $W$ is nondegenerate.
- The $F/J$-form has radical some $I_v$.

**The subgroups $R(G_v)$.** By (1), each $R(G_v)$ is proper in $F$, and an annihilating functional gives a form killing $I_v$. That form is unique, since it factors through $W/I_v$. So the three $R(G_v)$ are distinct maximal subgroups of $F$, and $m=3$. The forms $\{t^*\wedge a^*,t^*\wedge b^*\}$ together with $\omega$ are invariant, so $V$ acts trivially on $F/K$.

**$K_M=K$.** Modulo $K$, let $h_0$ represent $h$. Then:
- $h_0$ commutes with $D$;
- $h_0^2\in K$, by comparing squares of $b_0$ and $b_0^{g_x}$;
- $h_0$ is fixed by $g_x$ and $g_y$, since it is represented by the inverted commutators $[b_0,g_x]$ and $[a_0,g_y]$;
- $h_0$ is fixed by $t^2$.

So $H=\langle J,h_0\rangle$ is central elementary in $M/K$. This gives $K_M\le K$, with equality by orders.

**Descent.** Put $Z_v=[R(G_v),G_v]\Phi(R(G_v))\le K$. These cannot all be trivial, or $F$ would be central elementary in $N$. Hence $Z_v=K$ for all $v$, which is a descent by Lemma 2(a). $\square$

### Theorem 11 (r9 Thm 12)

$|P|\ge4096$.

**Proof.** By Corollary 7 and Lemma 6(ii), a witness of order 2048 is a plane or regular. Lemmas 9 and 9′ exclude the plane, and Lemma 10 excludes the regular action. $\square$

## 3. Order 4096: sizes and the order-eight factor

### Theorem 12 (r9 Thm 16)

If $F$ is elementary, then $|N/F|\ge64$.

At $|P|=4096$, we have $|F|=16$, $|N/F|=64$ and $d(F)\ge3$, and $N/F$ is one of $C_4\times C_2^4$, $C_4^2\times C_2^2$ or $C_8\times C_2^3$.

**Proof.**
- **$|N/F|=32$.** The case where $F$ is elementary or $|F|=32$ is excluded by **(I1)**. Lemma 2(b) supplies the exterior involutions within the class, because descent preserves elementary $F$ and keeps $|N/F|=32$ (Corollary 7).
- **Order 4096.** $|F|\,|N/F|=1024$ with $|F|\ge16$ and $|N/F|\ge32$. The pair $(32,32)$ is excluded by (I1), so $(|F|,|N/F|)=(16,64)$.
- **The types.** Those of rank $\ge4$ and exponent $\ge4$ are read off from `part2.out` (a).
- **$d(F)\ge3$.** This follows from (B4) and (B7). $\square$

### Proposition 13 (r9 Prop 17; valid at every order)

Suppose $N/F\simeq C_8\times C_2^3$ and exterior involutions exist. Then $D/F\simeq C_4\times C_2^2$, $D/H\simeq C_8\times C_2$, $H/J\simeq C_2^2$, and the action is the plane.

The proof uses only the abelian quotients, $\Delta=\tau-1$, the shifted lifts and Lemma 5, together with r10 L1: $D/H$ embeds in a group of exponent 8. **It does not use $|F|$.** $\square$

### Theorem 14 (r10 Thm 8)

At $|P|=4096$, $N/F\not\simeq C_8\times C_2^3$.

**Proof.** This is imported from **(I2)**, with the missing sentence of r10 supplied as follows.

Put $U=D/H\le Y_M=M/H$. Then $2U\le 2Y_M$. Since $U\simeq C_8\times C_2$, $|2U|=4$, and $|2Y_M|=4$. So **$2U=2Y_M$** (review issue 8; draft 1 had the inclusion reversed).

`review_1.md` (audit 12–14) confirms the remaining steps:
- only the order of $F/J$ is used until A5;
- the fixed norm generates $2Y_M$, which forces $\Delta U=U[2]$;
- the square congruence and two applications of the tensor argument of Lemma 9 complete $r=2$;
- the radical/hyperplane arguments of Lemma 9′ complete $r=1$. $\square$

## 4. Order 4096, $Y=N/F\simeq C_4\times C_2^4$ (r11 §§1–4)

**Setting.**
- $|H|=|F|=16$ and $d(F)\ge3$.
- $Z_0=D/F\simeq E$ is elementary of order 16, and $B\cap D=F$.
- $X/F=L$, $X_0/F=S$ and $C_v/F=I_v$.
- $Y_M=M/H$, $U=D/H$, $\Delta=\tau-1$, $\Delta U=X_0/H$.
- $|F/J|=|H/J|=2^{\dim S}$.
- $D'\le J$, $[F,M]\le J$ and $[H,N]\le J$.

### Lemma 15 (r11 L1)

$R$ is monotone, $R(G_v)=[C_v,N]\Phi(C_v)$ (Lemma 3(e)), and (1) holds.

**Proof.** Monotonicity holds because $Y_1\le Y_2$ implies $Y_1'\le Y_2'$ and $\Phi(Y_1')\le\Phi(Y_2')$. The rest is Lemma 3(e) together with $D/F\simeq E$. $\square$

### Lemma 16 (row 9 is impossible; r10 review II)

**Proof.**

**Sizes.** In row 9, $S=L$ has dimension 3, so $|J|=2$. Each successive cyclic difference quotient of $\Delta$ on $U$ has order $\le2$, while $|\Delta^2U|\ge4$ and $|\Delta^3U|\ge2$. Hence $|K|=4$ and $K\cap J=1$.

**Consequences.** $F$ and $H$ are elementary. The common image line gives $[H,g_v]J=K_M$, so $|K_M|\le4$, and $[H,X]=1$.

**The action on $K_M$.** $D$ and every $m_v$ centralize $K_M$:
- $[h^m,d]=[h,d]$;
- $g_v$ fixes the inverted elements $[h,g_v]$;
- $t^2$ centralizes $H$.

**Contradiction.** $[K,N]$ projects onto $\Delta^3U\ne0$, whereas $[K_M,M]=1$. This contradicts transport through $M\simeq N$. $\square$

### Lemma 17 (r11 L3: rows 1–6 and 8)

**Statement.**
- $X/H$ is elementary and $|F/J|=4$.
- $T=A\cap F$ satisfies $T/J\simeq 2Y_M$, which has order 2.
- $\Phi(D)\le T$ and $m_v^2\in T$.
- Either $K\le J$ (the **short** case) or $JK=T$ (the **long** case).

**Proof.**
- $\dim S=2$ in these rows (Lemma 6(iii)), so $|F/J|=4$ by Lemma 32a.
- $\Delta$ on $M/H$ kills $2Y_M$ and has elementary image.
- $KH/H=\Delta^2U+2\Delta U$ has order $\le2$, and lies in $TH/H$ when nonzero. $\square$

### Lemma 18 (r11 L4: in the long case, $T$ is central elementary in $P$)

**Proof.**

**Case $|K|=2$.** This is as in Lemma 9, Step 0.

**Case $|K|=4$.** Put $C=J\cap K$.

*$H$ and $F$ are elementary.* If $[J,t]\ne1$, then:
- $\Phi(H),\Phi(F)\le C$;
- if they are nontrivial, both equal $C$, and $\Phi(X_0)=C$;
- monotonicity then makes every $\Phi(C_v)\supseteq C$, with equality on one line and hence on all;
- this is a descent.

So $H$ and $F$ are elementary.

*$[H,D]\le C$.* Modulo $C$, put $b_d(hJ)=[h,d]$. This map is bilinear. From $[d^2,m_v]=[d,m_v]^2[[d,m_v],d]$ we get $b_d(\delta_vd)=0$. On the plane $D/X_0$ the form $(d,e)\mapsto b_d(\delta_ve)$ is therefore alternating. Rank 1 of $d\mapsto b_d$ kills every such form, contradicting the spanning of the $\delta_v$. Rank 2 forces each $\delta_v$ to give the unique nonzero alternating form, which is impossible since the restrictions are faithful and add.

*$J$ is central.* Conjugating by $t$ gives $[H,F]=1$. A direction $v_0$ with $[t,m_{v_0}]\in X_0$ gives $[H,m_{v_0}]\le C$. The maps $hJ\mapsto[h,m_v]C$ add, and each kills $\delta_vE$, so both vanish. This contradicts $K_M=J$ unless $J$ is central.

*Centralizing $K$.* Show $[F,X]=1$. In row 8 this uses $e\in X\setminus X_0$:
- if $[e,t]\in T$, adjust $e$ by $F$;
- otherwise put $e$ in a $C_v\not\le X_0$; then $[R(G_v),G_v]$ would have order $\ge4$, against the bound on the line with $C_v=X_0$.

(r11 lines 95–104.) $\square$

### Lemma 19 (r11 L6: the intrinsic even subgroup; scope: $D/F$ elementary, as in §4)

In rows 1–8,
$$E_0(N)=D\langle t^2\rangle,\qquad E_0(G_v)=\langle D,t^2,g_v\rangle.$$

**Proof.** $E_0(Y_0)$ is the preimage of the elements of $Y_0^{ab}$ killed by 2. We have $C_v/F\le D/F$, which is elementary, and $N/D\simeq C_4$. So an element of $N$ squares into $C_v$ exactly when its $t$-coordinate is even. Finally $g_v^2=1$. $\square$

**Scope warning (review issue 1).** The proof uses that $D/F$ is elementary, so that every $d\in D$ squares into $F\le C_v$. It is **false** for $D/F\simeq C_4\times C_2^2$; see Remark 9.1.

### Lemma 20 (r11 L7: the short case has a central plane)

If $K\le J$, then $|K|=2$, $J$ is central elementary in $P$, and $X_0$ is abelian.

**Proof.** This is r11 lines 129–143. The steps are:
- $K=J$ gives descent;
- distinct $K$ and $K_M$ generate a central $J$;
- for $K=K_M$, one gets $\Phi(H)=\Phi(F)=1$, then $R(G_v)=J$ on lines with $C_v\le X_0$, then $[J,G_v]\le K$;
- in row 8, $w_v=[t^2,g_v]=e_v^te_v$ and $\gamma_3(E_0(G_v))\le K$ is trivial by descent, which gives $[H,D]=1$ and $J=K[H,t]$ fixed by $M$. $\square$

### Lemma 21 (r11 L8: the intrinsic rank-one matrix)

In the short case, put
- $Z_M=\Omega_1(Z(M)\cap H)$, which contains $J$;
- $\lambda$ = the squaring functional $M/A\to 2Y_M$, and $p=\lambda|_D$.

Let $l$ be **any nonzero functional on $H/J$ that annihilates $Z_M/J$**. (This is the scope of the rank-one assertion; review issue 3.)

Then the matrix $(dX_0,v)\mapsto l([d,m_v]J)=l(\delta_vd)$ has rank 1. It equals $p(d)\rho(v)$ if $p\ne0$, and $\rho'(d)\lambda(m_v)$ if $p=0$.

**Proof.** The commutator pairing into $F/Z_N$ vanishes on $E_0(N)\times E_0(N)$. By transport, the pairing into $H/Z_M$ vanishes on $\ker\lambda\times\ker\lambda$. So $l\circ(\text{pairing})=\lambda\wedge\mu$. It also kills $D\times D$, and the claim follows (r11 lines 145–152). $\square$

### Lemma 22 (r11 L9–L10: the short case is impossible)

This is imported from **(I3)**.
- **Non-elementary kernels.** The three square orders of $(E_0(G_v))'$ have logarithms summing to 2 or 4, which is not divisible by 3.
- **Elementary kernels.** These are excluded by the identities $[f_d,d]=[a,t]^{p(d)}$, by $\gamma_3(E_0(G_v))=\langle b_d(\delta_ve)\rangle$, and by the diagonal triple identity. $\square$

### Lemma 23 (r11 L5: the long case is impossible; quantifiers corrected per review issue 6)

**Proof.**

**The central subgroup and the functional $l$.** By Lemma 18, $T$ is central elementary of order 8, and $T\le\Omega_1(Z(N)\cap F)$. Transport gives $|\Omega_1(Z(M)\cap H)|\ge8$, and this subgroup contains $J$. It is proper, since otherwise $K_M=1$. Hence there are:
- a nonzero functional $l$ on $S=H/J$;
- an element $s\in J$;
- a map $b:M\to J$, additive because $[H,M]\le J$ is central,

such that
$$h^2=s^{l(hJ)},\qquad[h,u]=b(u)^{l(hJ)}.$$

**A good pair.** The mixed values $\delta_vd$ ($v\in V$, $d\in D$) span $S$ and $l\ne0$. So there is a **good pair** $(v_0,d_0)$ with $l(\delta_{v_0}d_0)=1$. For a good pair $(v,d)$, Lemma 3(b) with $h=[d,m_v]$ and $d^2\in T$ central gives
$$1=[d^2,m_v]=h^2[h,d]=s\,b(d),$$
so $b(d)=s$. Similarly $b(m_v)=s$, because:
- $[d,g_v]$ differs from $[d,m_v]$ by a central factor in $T$, since $[D,t^2]\le K$;
- it is inverted by $g_v$;
- $t^2$ centralizes $H$.

**Generation.**
- *Fix $v_0$.* The map $d\mapsto l(\delta_{v_0}d)$ is a nonzero homomorphism $D\to\mathbb F_2$. Its value-1 set is a coset of an index-two subgroup, and it generates $D$.
- *Fix $d_0$.* Rows 1–6 and 8 have $pq=0$, so $v\mapsto l(\delta_vd_0)$ is a nonzero linear functional on $V$. It takes the value 1 on exactly two directions, and these are independent.

So $b(D)=b(m_{v})=\{s\}$ on generators, and therefore $K_M=[H,M]\Phi(H)\le\langle s\rangle$.

**The unquantified version is false.** "For every $v$ the good $d$ generate $D$" fails. `verify_2.out` V4 enumerates all $(\text{configuration},l)$ pairs with $pq=0$:

| dimension | pairs | failures of the corrected quantifiers | pairs where some $v$ has no good $d$ |
|---|---|---|---|
| 4 | 54 | 0 | 54 |
| 5 | 1,014 | 0 | 702 |

**Conclusion.**
- *If $|K|=4$:* $|K_M|=4>|\langle s\rangle|$, a contradiction.
- *If $|K|=2$:* $H$ is elementary (Lemma 18). Taking $h$ with $l(hJ)=1$ gives $s=h^2=1$. So $b=1$ on the generating set $\{$good $d\}\cup\{m_v,m_{v'}\}$ of $M$, giving $[H,M]=1$ and $K_M=\Phi(H)=1$. This is a contradiction. $\square$

### Lemmas 24–25 (r11 L11–L12: row 7 is impossible; branches separated per review issue 5)

**Setting.**
- Basis $(t,a,b,h,c)$ of $W$, with $\delta_xt=a$, $\delta_yt=b$, $\delta_xb=\delta_ya=h$, and $c\in E$ fixed. Lifts in $D$ carry the same letters, with $h$ lifted in $H$.
- $|J|=8$, $A=X_0$ and $K,K_M\le J$.
- $U_1=F/K$ with $m=\dim U_1\le3$, and $Z=J/K$ with $\dim Z\le2$.
- In $U_1$:
$$f_i=\beta(a_i,t),\ z=\beta(c,t),\ w=\beta(a,b),\ k=\beta(h,t),\ r_i=\beta(a_i,c),\ u_i=\beta(a_i,h),\ u=\beta(h,c),$$
  where $a_1=a$ and $a_2=b$.
- $D_1,D_2$ are the differences of $x,y$ on $U_1$.

**Lemma 24 (commutator table, r11 L11).** $u=0$. Moreover **$V$ fixes $Z$ pointwise**, and then $u_1=u_2=q(h)=0$.

**Proof.** The equivariance table is r11 lines 237–242. On $Z$, $D_1$ and $D_2$ are zero or copies of one rank-one square-zero map, since a 2-subgroup of $\mathrm{GL}_2(2)$ has order $\le2$. The entries on $r_i,r_j$ then give $u=0$.

**Branch (α): suppose $V$ does not fix $Z$.** Then:
- $m=3$, and $K,K_M$ are distinct normal (hence central) lines;
- $H$ and $F$ are abelian, and in fact elementary: otherwise squaring commutators gives intrinsic scalar forms of ranks 2 and 4 on the two kernels;
- adapt the basis so that $D_1|_Z=0\ne D_2|_Z$; then $u_1=u_2=0$;
- the map $v\mapsto f_v+Z$ has rank 1, with kernel $v_0$, and $P_{v_0}=Z$ while the other two $P_v$ are planes meeting $Z$ in $Z^V$;
- this forces $f_{v_0}\notin Z^V$ and $w+k\ne0$.

From these one derives:
- $[F,X]=1$ and $[H,D]=[J,D]=1$;
- $m_1$ centralizes $H$, so $[N:C_N(F)]=2$ by transport;
- the planes $P_v$ are distinct, and $R(G_v)=KK_M\langle f'_v\rangle$ with $f'_v=[[t,g_v],t]$ fixed by $g_v$.

Fix $n_0\in N\setminus C_N(F)$. The map $F/KK_M\to K$, $z\mapsto[z,n_0]$, is a **nonzero functional**. The three $f'_v$ represent the three nonzero vectors of its domain, so **exactly one** $[R(G_v),G_v]$ is trivial. This contradicts isomorphism.

So branch (α) is impossible, and $V$ fixes $Z$. The table and the square identities then give $u_i=q(h)=0$. $\square$

**Lemma 25 (r11 L12; the fixed branch).** Row 7 is impossible.

**Proof.** Now $V$ fixes $Z$.

**$K_M=K$.** Modulo $K$, the element $h$ commutes with $D$ and satisfies $h^2=1$. The commutators $[a_j,g_i]$ represent $hJ$ and are inverted, so $h$ is fixed by $g_i$ and $m_i$. Hence $K_M\le K$, with equality by orders. It follows that $\Phi(A)\le K$, $N^4\le K$ and $t^4\in J$.

**Branch (β1): $\lambda(a)=\lambda(b)=0$.** Then $\Delta(X/H)=0$, so $\tau^2=1$ on $Y_M$ and $m_v^2\in H$. The hyperplane $E_0(M)/A$ then carries a scalar form of rank 4. But on $E_0(N)/B=E$ every scalar form has $h$ in its radical, so has rank $\le2$. This contradicts transport.

**Branch (β2): some $f_i\notin Z$.** Then:
- $D_i=0$ on $U_1$, $w=k\ne0$ and $r_1=r_2=0$;
- $R(G_v)/K=\langle f_v,w,q(a_v)\rangle$;
- $m=3$ and $|K|=2$;
- the three $R(G_v)$ are **distinct planes containing $\langle w\rangle$, which cover $U_1$**.

Since $[F,P]\le K$ and $\Phi(F)\le K$, each $[R(G_v),G_v]\Phi(R(G_v))\le K$. They cannot all be trivial, or $F$ would be central elementary in $N$. So all equal $K=K_M$. The rule $Y\mapsto[R(Y),Y]\Phi(R(Y))$ on the overgroups, with $R$ on the kernels, gives a descent. $\square$

**Note on the branches.** "Three distinct $R$-planes" occurs in both branches, but with different consequences:
- in (α), they combine with the nonzero functional to give exactly one trivial value;
- in (β2), their covering gives descent.

### Proposition (r11 Prop 13)

At order 4096, $Y\not\simeq C_4\times C_2^4$.

**Proof.** By Lemma 6(iii) the module is one of rows 1–9.
- Row 9 is Lemma 16.
- Rows 1–6 and 8 are excluded by Lemma 17 together with Lemma 23 (the long case) and Lemma 22 (the short case).
- Row 7 is Lemmas 24–25. $\square$

## 5. Order 4096, $Y\simeq C_4^2\times C_2^2$ (r11 §5)

**Setting.** $Z_0=D/F\simeq C_4\times C_2^2$ and $\pi:Y\to W$. Put
$$O=\pi(Y[2])=\pi(Z_0[2]),\qquad \eta_v=\sigma_v-1\text{ on }Y,\qquad Q=X_0/F.$$

**Plane, $S=O$, $|Q|\in\{4,8\}$.** These hold by Lemma 31 (§7), which is proved at every order.

### Lemma 29a ($|Q|=8$ is impossible; r10 review I, restated in r11 lines 324–331)

**Proof.**

**Sizes.** If $|Q|=8$, then $X=X_0$ and $|J|=2$. Both ranks of $\Delta$ are 1, so $\Delta Y_M=\Delta U\supseteq 2Y_M$.

**$2U=2Y_M$.** If $|2U|\le2$, then $2\Delta U=0$, so $\Delta$ kills $2Y_M\le U$, contradicting $|\ker\Delta|_U|=2$. So $2U=2Y_M$ and $U\simeq C_4^2$. Moreover $\Delta^2U=2U$, which gives $|K|\ge4$.

**$K_M$.** The fixed plane gives $K_M\le H\cap B$, which has order 4. So $K_M=H\cap B$ is elementary.

**Two alternatives.**
- *Injective projection of the $\eta_vY$.* Then $\eta_vQ\le\eta_vY\cap2Y=0$, so $K_M\le J$, which is impossible.
- *Otherwise.* Each $\eta_vY$ is the full preimage of $I_v$ in $Z_0[2]$. Then $F$ and $H$ are abelian of type $C_4\times C_2^2$, and $C_v=FH_v$. Exactly one of the $H_v$ equals $H[2]$. So the square subgroups of the $C_v$ have orders $2,4,4$, a contradiction. $\square$

### The common order-four data (r11 lines 333–353)

Here $|Q|=4$, $\pi(Q)=S$, $|J|=4$ and $K_M\le J$.

**The generator $d$.** $Q$ misses $2Z_0$, so $D/X_0\simeq Z_0/Q\simeq C_4$. **Fix $d\in D$ with $dX_0$ generating $D/X_0$.** Then:
- $D=\langle d,H,F\rangle$ and $d^4\in J$;
- $U=\langle dH\rangle\oplus\Delta U$;
- $X\le X_*:=X_0\langle d^2\rangle$;
- $dB,tB$ form a basis of $W$ modulo $S$.

**The bijection.** In both ranks, some $C_{v}\le X_0$, and $\delta_v(dB)$ runs over the three nonzero vectors of $S$:
- in rank 1, choose $t_0$ in the common kernel;
- in rank 2, each $\delta_v$ induces $W/S\to S$ bijectively, and the $\delta_v$ add.

Hence
$$V\to H/J,\qquad v\mapsto h_v:=[d,m_v]J$$
is an isomorphism (with $h_0=0$). It is independent of the lifts, since $D'\le J$.

**$T$ and $K$.** Put $T=A\cap F$ and $f=[d,t]$. Then $TH/H=\Delta U\cap2Y_M$ and $|T/J|=2$. Also $KH/H=\Delta^2U+2\Delta U=TH/H$, and $fT$ generates $F/T$. Hence $T=JK$ and $2\le|K|=|K_M|\le4$.

### Lemma 29b ($|K|=2$ is impossible; r10 review III–IV, r11 lines 355–386)

**Proof.**

**Abelian structure.**
- $K\cap J=1$, so $[F,D]=[J,N]=1$.
- $L_0=K_M$ is a central line.
- $F$ and $H$ are abelian, and $X_*$ is abelian.
- $J$ is central elementary, generated by the commutators $[H,d],[H,t]$, which $M$ fixes.

**Coordinates.** Write $[h,d]=(a(hJ),0)$ and $[h,t]=(c(hJ),b(hJ))$ in $J=L_0\oplus\langle\cdot\rangle$.

**Counting rank-four forms.** On $M$ there are exactly two scalar forms of rank 4. Matching this count on $W$ forces $a,b$ to be independent. Consequently $C_M(H)$ maps onto $V$, $C_N(F)=D\langle t^2\rangle$, and $[f,t]$ generates $K$.

**$\Delta U$ elementary.** $C_N(F)$ has an abelian subgroup of index 2, so its scalar forms have rank $\le2$. But $C_M(H)$ contains $d^2,f$ and the two adjusted lifts, which give rank $\ge4$. Contradiction.

**$\Delta U$ cyclic, rank 1.** The square orders of the $C_v$ are $2,4,4$. Contradiction.

**$\Delta U$ cyclic, rank 2.**
- $t^2$ centralizes $N$, and $d^2$ centralizes $M$.
- $h^2=[h,d]$ for all $h\in H$.
- Define $\chi$ by $[h,m]=[h,d]^{\chi(m)}$, and put $\kappa=\chi+\rho$. The function $\kappa$ is linear in $v$ and equals 1 on the two directions with $a(h_v)\ne0$.
- Inversion of $w_v=[t,g_v]$ gives $(1+\kappa(v))\,a(h'_vJ)=\ell(v)\,d^4$.
- The right side is linear in $v$ and vanishes on two independent directions. The left side is nonzero on the third direction.

This is a contradiction. $\square$

### Lemma 26 (r11 L14; product-square identity)

Assume $|K|=|J|=4$, $K_M=J$ and $C=K\cap J$ of order 2. Then $K$ and $J$ are elementary and central in $N$ and $M$ respectively, $F$ and $H$ are abelian, and $X_0/T$ is elementary.

**Proof.**

**Normal lines and abelian $F$, $H$.** $J/C$ and $K/C$ are normal lines. For centrality and abelianness, see r11 lines 395–403: monotonicity plus descent on $C$.

**$X_0/T$ is elementary.** We have $|F/T|=2$, $H/J$ is elementary, $[H,F]\le J\le T$ and $\Phi(F)\le T$. By Lemma 3(a), which holds with no hypothesis,
$$(hf)^2=h^2f^2[f,h]^f\in T.$$
Here $h^2\in J$, $f^2\in T$ and $[f,h]\in J$, and $T\trianglelefteq P$. Since $X_0/T$ is abelian (all three commutator groups lie in $T$) and generated by elements of order $\le 2$, it is elementary. $\square$

### Lemma 27 (r11 L15; exponent four and coincidence of the Frattini subgroups)

$F/J$ is elementary, and $H$ and $F$ are elementary.

**Proof.**

**Exponent 4.** $Y$ and $Y_M$ have exponent 4. Since $2(y+2z)=2y+4z=2y$, membership in $Y[2]$ depends only on the class modulo $2Y$. This is what the transport of the radical line $fA$ uses.

`sanity.out` C7 confirms this, with a control showing exponent 4 is needed:

| group | pairs | failures |
|---|---|---|
| $C_4^2\times C_2^2$ | 4,096 | 0 |
| $C_8\times C_2$ (control) | 256 | 64 |

**The Frattini subgroups coincide.** We have $\Phi(H),\Phi(F)\le C$ with $|C|=2$, and $|\Phi(H)|=|\Phi(F)|$ by $H\simeq F$. Suppose both are nontrivial, so both equal $C$. Then:
- $\Phi(X_0)=C$, by Lemma 3(a) and $[F,D]\le C$;
- $\Phi(C_v)\supseteq C$, with equality on a line where $C_v\le X_0$, hence on all lines;
- this gives a descent by $C$, using $\Phi(Y')$ on all five groups.

So $H$ and $F$ are elementary. $\square$

### Lemma 27a (r11 L16)

$J$ and $K$ are central in $P$, and $[H,X_*]=1$.

**Proof.** This is r11 lines 409–414. Both are normal elementary subgroups of order 4, centralized by the relevant kernels. The centralization uses $[d^2,M]\le J$ and the fixed $d$. $\square$

### Lemma 28 (r11 L17: $|K|=4$ is impossible; gap filled)

**Proof.**

**The subgroup $C_H(M)$.**
- $T=JK$ is central elementary of order 8 (Lemma 27a), and $T\le\Omega_1(Z(N)\cap F)$.
- Equality holds, because $|F|=16$ and $F\not\le\Omega_1(Z(N))$ (otherwise $K=1$).
- By transport, $|\Omega_1(Z(M)\cap H)|=8$, and $J\le\Omega_1(Z(M)\cap H)$ since $J$ is central elementary.
- $H$ is elementary (Lemma 27), so $C_H(M)=Z(M)\cap H=\Omega_1(Z(M)\cap H)$ has order 8.

**Two directions centralize $H$.**
- $H$ is abelian and $[H,M]\le J\le Z(M)$, so Lemma 3(f) applies. Each $\phi_m:h\mapsto[h,m]$ is a homomorphism with kernel $C_H(m)\supseteq C_H(M)$, of index 2.
- By the bijection $v\mapsto h_v$ (common order-four data), the $h_v$ are the three nonzero vectors of the plane $H/J$, and $C_H(M)/J$ is one line. So for two independent $v$, the element $h_v:=[d,m_v]$ lies outside $C_H(M)$.
- For such $v$, $m_v$ centralizes $h_v$:
  - $[d,g_v]$ is inverted by $g_v$ and lies in $HK$, which is elementary abelian; hence $[d,g_v]^2=1$, so inversion by $g_v$ means $g_v$ fixes it;
  - $[d,g_v]=[d,t^{2\epsilon_v}]\,[d,m_v]^{t^{2\epsilon_v}}$, with $[d,t^2]\in K$ central;
  - $t^2$ centralizes $H$, since $[H,t]\le J$ is central elementary, so $[h,t^2]=[h,t]^2=1$.

  Hence $g_v$ fixes $[d,m_v]$, and so does $m_v=g_vt^{-2\epsilon_v}$.
- Therefore $\ker\phi_{m_v}\supseteq\langle C_H(M),h_v\rangle=H$ for two independent $v$.

**Conclusion.** $M=\langle D,m_x,m_y\rangle$ and $D=\langle d,H,F\rangle$, with $[H,H]=1$ and $[H,F]=1$ (Lemma 27a). By Lemma 3(f),
$$K_M=[H,M]\Phi(H)=[H,d].$$
Its order is at most $[H:C_H(d)]\le[H:C_H(M)]=2$. This contradicts $|K_M|=|J|=4$. $\square$

### Theorem 30: every witness has $|P|\ge8192$

**Proof.**
- Theorem 11 gives $|P|\ge4096$.
- At 4096, Theorems 12 and 14 leave $Y\in\{C_4\times C_2^4,\ C_4^2\times C_2^2\}$.
- §4 excludes the first type.
- For the second, Lemma 31 excludes the regular action, Lemma 29a excludes $|Q|=8$, Lemma 29b excludes $|K|=2$, and Lemma 28 excludes $|K|=4$. $\square$

**Dependency table (corrected; review issue 3).**

| result | depends on |
|---|---|
| L1 | B1 |
| L2 | B1, B2 |
| Thm 4 | L2, B6 |
| L5 | L2, L3(c,d), Thm 4 |
| L6 | L5 (pure linear algebra) |
| Cor 7 | L6, B4, B5, B7 |
| L8–10 | L3, L5–7, B3, B9 |
| Thm 11 | Cor 7, L6(ii), L8–10 |
| Thm 12 | I1, Cor 7, B4, B7 |
| Prop 13 | L5, r10 L1 |
| Thm 14 | I2, Prop 13 |
| L15–19 | L3, L5, L6(iii), L32a |
| L20–22 | L15–19, I3 |
| L23 | L18, L3(b) |
| L24–25 | L15, L3(e) |
| L29a–b | L31 and the order-four data |
| L26–28 | the order-four data (§5), L29b ($\lvert K\rvert=4$), L3(a), L3(f) |

L18 is used only in L23. The hypothesis $|K|=|J|=4$ of L26–28 comes from §5 (L29b), **not** from L18.

**GAP status of Part I.** The identities L3, the module lemma L6, the tensor step of L9, the quantifiers of L23, exponent four in L27 and the homomorphism/kernel statement of L28 were tested mechanically on small groups or modules. **No** test group satisfies the full witness hypotheses (`review_1.md` sweep: no such input through order 128, and none in an order-256 sample). The witness-dependent implications are therefore checked only by proof, not by computation.

---

# Part II. Order 8192

## 6. Size and type table

Let $|P|=8192$. By Theorem 30 this is a **least** witness. Hence the following apply:
- Lemma 2 (exterior involutions on every line);
- c2 H2.3, H2.4 and H2.5;
- c3 H5 (under its non-escaping hypothesis);
- c3 H8.3.

**Size constraints.** We have $|N|=2^{11}$, $|F|\ge16$ and $|N/F|\ge32$. If $|N/F|=32$, Theorem 12 (I1) forces $F$ non-elementary with $|F|=64$.

`part2.out` (a) lists the possible types:

| $\lvert F\rvert$ | $Y=N/F$ | $d(N)$ | $D/F$ | $B\cap D=F$? |
|---|---|---|---|---|
| 64 | $C_4\times C_2^3$ | 4 | $C_2^3$ | yes |
| 32 | $C_4\times C_2^4$ | 5 | $C_2^4$ | yes |
| 32 | $C_4^2\times C_2^2$ | 4 | $C_4\times C_2^2$ | no |
| 32 | $C_8\times C_2^3$ | 4 | $C_2^4$ or $C_4\times C_2^2$ | no |
| 16 | $C_4\times C_2^5$ | 6 | $C_2^5$ | yes |
| 16 | $C_4^2\times C_2^3$ | 5 | $C_4\times C_2^3$ | no |
| 16 | $C_8\times C_2^4$ | 5 | $C_2^5$ or $C_4\times C_2^3$ | no |
| 16 | $C_4^3\times C_2$ | 4 | $C_4^2\times C_2$ | no |
| 16 | $C_8\times C_4\times C_2^2$ | 4 | $C_4^2\times C_2$, $C_8\times C_2^2$ or $C_4\times C_2^3$ | no |
| 16 | $C_{16}\times C_2^3$ | 4 | $C_4\times C_2^3$ or $C_8\times C_2^2$ | no |

For $C_8\times C_2^3$, Lemma 32 below forces $D/F\simeq C_4\times C_2^2$.

## 7. Order-free structure lemmas (all assume exterior involutions on every line)

### Lemma 31 ($C_4^2\times C_2^2$ forces the plane with $S=O$)

Suppose $Y\simeq C_4^2\times C_2^2$. Then:
- the action is a plane and $S=O$;
- $X/F\le Z_0[2]$ and $|Q|\in\{4,8\}$;
- $|\eta_vY|=4$ if $r=2$, and $|\eta_vY|\in\{2,4\}$ if $r=1$.

**Proof.**

**Structure of $Y$.** Since $t^k\in D$ iff $4\mid k$, we have $Y=\langle tF\rangle\oplus Z_0$ with $Z_0\simeq C_4\times C_2^2$. Also $\ker\pi=2Y\le Y[2]$ (exponent 4), so
$$\pi^{-1}(O)=Y[2].$$
$O=\pi(Z_0[2])$ is an invariant plane, because $Y[2]$ is characteristic.

**Images.** $C_v/F=\eta_vY$ by (B8) in $G_v/F$. These have equal orders. Also $\eta_v^2=-2\eta_v$, from $\sigma_v^2=1$.

**The regular case is impossible.**
- Every invariant plane of $E$ contains $h$.
- The $\delta_v(tB)$ represent the three nonzero classes of $E/\langle h\rangle$. Choose $y$ with $\delta_y(tB)\in O$ and $x$ with $\delta_x(tB)\notin O$. Since the regular relations are basis-independent, this is allowed.
- Put $a_0=\eta_x(tF)$, $b_0=\eta_y(tF)$ and $h_0=\eta_xb_0$. Then $b_0\in Y[2]$, while $a_0$ has order 4.
- $\eta_y$ kills $b_0$ (since $\eta_yb_0=-2b_0=0$) and $h_0$. So $|\eta_yY|\le4$, because $tF,a_0,b_0,h_0$ generate $Y$ modulo $2Y\le\Phi(Y)$.
- But $\eta_xY\supseteq\langle a_0,h_0\rangle$, which has order 8.

This contradicts equal orders.

**$S=O$.** In the plane, $S=L$ is fixed pointwise. If $S\ne O$, then $E=S+O$, so $S=\sum\delta_vE=\sum\delta_vO\le O$, a contradiction.

**Orders.**
- $X$ is generated by the $C_v$, so $\pi(X/F)=\sum_vI_v=L=O$. Hence $X/F\le\pi^{-1}(O)\cap Z_0=Z_0[2]$, which has order 8.
- $\pi(Q)=S$ has order 4, so $|Q|\ge4$.
- For $r=2$: $\pi(\eta_vY)=I_v=S$, so $|\eta_vY|\ge4$. If $|\eta_vY|=8$, then $\eta_vY=Z_0[2]$ and $\eta_v^2=-2\eta_v=0$ on it. So $\eta_v$ factors through $Y/Z_0[2]\simeq C_4\times C_2$, whose elementary images have order $\le4$. Contradiction.
- For $r=1$: $\pi$ restricted to $Z_0[2]$ has kernel $2Z_0$ of order 2, and $|\pi(\eta_vY)|=2$, so $|\eta_vY|\in\{2,4\}$. $\square$

### Lemma 32 ($C_8\times C_2^3$)

The plane holds, $D/F\simeq C_4\times C_2^2$, $D/H\simeq C_8\times C_2$, $H/J\simeq C_2^2$, and $|F/J|=|H/J|=4$.

**Proof.** Apply Proposition 13. Then $|F/J|=|HF/F|=|H/J|$. $\square$

### Lemma 32a

If $B\cap D=F$, then $X_0/F\simeq S$ and $|F/J|=|H/J|=2^{\dim S}$.

**Proof.** The map $D/F\to E$ is injective, and it carries $HF/F$ onto $HB/B=S$ (Lemma 5(i)). Moreover $|HF/F|=|H/J|=|F/J|$, since $|H|=|F|$. $\square$

## 8. The rank-two case at order 8192 (corrected per review issue 2)

### Proposition 33

Let $|P|=8192$ and suppose $d(F)=2$. Then all of the following hold:
- $|F|=16$;
- $F\simeq H\simeq C_4\times C_4$;
- $|J|=2$ and $H/J\simeq C_4\times C_2$;
- $D/F$ is **not** elementary; in particular $Y\not\simeq C_4\times C_2^5$, and in type $C_8\times C_2^4$ we have $D/F\simeq C_4\times C_2^3$.

In every other row of §6, $d(F)\ge3$.

**Proof.**

**Step 1: the quotient $Q$.** Since $H\simeq F$, we have $d(H)=2$. By (B7), $[H:J]\ge8$. Put $Q:=HF/F\simeq H/J$. It is a quotient of a 2-generator group, so $d(Q)\le2$. If $Q$ were elementary, then $|Q|\le4$. So **$Q$ is not elementary, and $Q\le D/F$**.

This excludes:
- $|F|=64$: here $D/F=C_2^3$;
- $C_4\times C_2^4$: here $D/F=C_2^4$;
- $C_4^2\times C_2^2$: here $Q\le X/F\le Z_0[2]$ is elementary by Lemma 31;
- $C_8\times C_2^3$: here $|Q|=4<8$ by Lemma 32;
- elementary $D/F$ when $|F|=16$.

So $|F|=16$ and $D/F$ is non-elementary.

**Step 2: $J$ and $F$.** $|H|=16$ and $[H:J]\ge8$ give $|J|\le2$, and $J\ne1$ by (B4). So $|J|=2$. By (B7), $\Phi(F)$ is noncyclic. So $F$ is one of the three 2-generator groups of order 16 with noncyclic Frattini subgroup (`part2.out` (b)): $\mathrm{SG}(16,2)=C_4^2$, $\mathrm{SG}(16,3)$ or $\mathrm{SG}(16,4)$.

**Step 3: $F$ is abelian.** Suppose not. Then $H$ is also nonabelian. We have $H'\le D'\le J$ and $F'\le D'\le J$, so $H'=F'=J$. For each line $v$, $F\le C_v=G_v'\le D$ (since $G_v/D$ is abelian), and so
$$J=F'\le C_v'\le D'\le J.$$
Hence the rule $Y_0\mapsto Y_0''$ takes the value $J$ on all five groups. This is a descent (Lemma 2(a)), contradicting least order. Therefore $F\simeq H\simeq C_4^2$.

**Step 4: $H/J$.** $H/J\simeq C_4\times C_2$ for every subgroup $J$ of order 2 (`verify_2.out` V5).

**Step 5: the remaining rows.** In every other row, $d(F)\ne1$ by (B4) and $d(F)\ne2$ by Steps 1–3. $\square$

**GAP** (`verify_2.out` V5).
- Among all 2-generator groups of orders 16, 32 and 64, no quotient of order $\ge8$ is elementary (0 cases).
- For the three groups of Step 2, every normal $J$ of order 2 with abelian quotient has $H/J\simeq\mathrm{SG}(8,2)=C_4\times C_2$, and $J=H'$ when $H$ is nonabelian.

## 9. The open classes at order 8192 (exact)

**Constraints common to all classes.** Every witness of order 8192 satisfies:
- $K\ne1$ (B3, B9), $J\ne1$ (B4), and $d(P)\le d(N)$ (Theorem 4);
- (c2 H2.5) $V$ acts faithfully on $D\Phi(N)/\Phi(N)$, $C_P(D)\le N$, and $Z(M)\le D$;
- (c2 H2.3) $Z(P)$ is noncyclic;
- **(c2 H2.4, added per review issue 8)** $\dim(\Omega_1Z(P)\cap\mathcal C(P))\ge2$ for every monotone isomorphism-invariant rule $\mathcal C$ that is nontrivial on the kernels. In particular $\dim(\Omega_1Z(P)\cap P')\ge2$ and, since the kernels have class $\ge3$ (B9), $\dim(\Omega_1Z(P)\cap\gamma_3(P))\ge2$;
- (c3 H8.3) $Z_2(P)\le M\Phi(P)\cap N$;
- (c3 H5) in the non-escaping case $\Omega_1Z(M),\Omega_1Z(N)\le D$, the invariant $d$ of H5 equals 1, since $8192<32768$;
- exterior involutions $g_v$ exist on every line (Lemma 2(b)).

The classes are as follows. $|J|$ is computed as $|F|/|F/J|$.

**O1.** $|F|=64$, $Y\simeq C_4\times C_2^3$, $D/F\simeq E\simeq C_2^3$, and $d(F)\ge3$. The action is either:
- **(O1p)** the plane, with $|F/J|=4$ and $|J|=16$; or
- **(O1r)** regular, with $|F/J|=2$ and $|J|=32$.

Lemma 8's conclusions ($X=HF$, $T=JK$, $K_M\le J$, $\Phi(D)\le T$) transfer to O1p, because their proof does not use $|F|$. The bounds $|K|\le4$ and $m\le3$ do not transfer.

**O2.** $|F|=32$, $Y\simeq C_4\times C_2^4$, $D/F\simeq E$, and **$d(F)\ge3$ in every row**. The sub-cases are:

| sub-case | rows | $\lvert J\rvert$ |
|---|---|---|
| (O2a) | rows 1–6, 8 | 8 |
| (O2b) | row 7 | 16 |
| (O2c) | row 9 | 4 |

**O3.** $|F|=32$, $Y\simeq C_4^2\times C_2^2$. The action is the plane with $S=O$, $r\in\{1,2\}$, and $d(F)\ge3$. The sub-cases are:
- **(O3a)** $|Q|=4$ and $|J|=8$;
- **(O3b)** $|Q|=8$ and $|J|=4$.

**O4.** $|F|=32$, $Y\simeq C_8\times C_2^3$. The action is the plane, with $D/F\simeq C_4\times C_2^2$, $D/H\simeq C_8\times C_2$, $H/J\simeq C_2^2$, $|J|=8$ and $d(F)\ge3$.

**O5.** $|F|=16$ and $|Y|=128$. The six types are:

| $Y$ | $d(N)$ | module input |
|---|---|---|
| $C_4\times C_2^5$ | 6 | dimension-6 modules are not classified |
| $C_4^2\times C_2^3$ | 5 | Lemma 6(iii) rows |
| $C_8\times C_2^4$ | 5 | Lemma 6(iii) rows |
| $C_4^3\times C_2$ | 4 | plane or regular |
| $C_8\times C_4\times C_2^2$ | 4 | plane or regular |
| $C_{16}\times C_2^3$ | 4 | plane or regular |

The possibilities for $F$ are:
- **(O5-3)** $d(F)\ge3$: $F\in\{C_4\times C_2^2,\ C_2\times D_8,\ C_2\times Q_8,\ \mathrm{SG}(16,13),\ C_2^4\}$;
- **(O5-2)** $d(F)=2$: $F\simeq H\simeq C_4^2$, $|J|=2$, $H/J\simeq C_4\times C_2\hookrightarrow D/F$ with $D/F$ non-elementary. This excludes $C_4\times C_2^5$, and the $C_2^5$ kernel of $C_8\times C_2^4$.

In type $C_4\times C_2^5$ (necessarily O5-3), Lemma 32a gives $|J|=16/2^{\dim S}$. Since $J\ne1$, this forces $\dim S\le3$.

### Remark 9.1 (retraction: r11 Lemma 6 does not transfer to O3)

Draft 1 marked "L6 ($E_0$): transfers: yes" for O2 **and O3**. For O3 this is **false**.

**The general obstruction.** In O3, $Z_0=D/F\simeq C_4\times C_2^2$, so
$$E_0(N)/F=Y[2],$$
which has order 16. On the other hand,
$$D\langle t^2\rangle/F=Z_0+\langle2tF\rangle$$
has order 32. A generator of the $C_4$ summand of $Z_0$ lies in $D$ but squares outside $F$, and outside $C_v$ when $C_v/F\le Z_0[2]$.

**An explicit model** (`verify_local.out`). Take $N=\langle t,d,e,f\rangle$ abelian of type $C_4\times C_4\times C_2\times C_2$ and $D=\langle d,e,f\rangle$. Let $V=C_2^2$ act by $d\mapsto de$ and $d\mapsto df$ respectively. In $P=N\rtimes V$, the three overgroups $G_v$ are all $\mathrm{SG}(128,1000)$, yet each $E_0(G_v)$ has order 32 rather than the 64 predicted by the transferred formula. (This $P$ is not a witness; it refutes only the transfer.)

**Corrected scope of the transfer of r11 arguments to O1–O4.**

| r11 argument | O1 | O2 | O3 | O4 |
|---|---|---|---|---|
| L2 (linear algebra) | dim 4: Lemma 6(ii) | yes | dim 4 | dim 4 |
| §1 identities, L1 / formula (1) | yes ($D/F\cong E$) | yes | **no** ($D/F\not\cong E$) | **no** |
| L6 ($E_0$) | yes | yes | **no** (Remark 9.1) | **no** (same obstruction: $D/F$ non-elementary) |
| L3 | n/a (dim 4) | yes, with $\lvert F/J\rvert=4$ and $\lvert T/J\rvert=2$ | n/a | n/a |
| Row-9 exclusion | n/a | **no** (uses $\lvert J\rvert=2$) | n/a | n/a |
| L4, L5, L7–L10 | — | **no** (use $\lvert K\rvert\le4$, $\lvert T\rvert=8$) | — | — |
| L11–L12 | — | **no** (use $m\le3$) | — | — |
| §5 $\lvert Q\rvert=8$ | — | — | **no** (uses $\lvert J\rvert=2$, $\lvert H\cap B\rvert=4$) | — |
| L14–L17 | — | — | **no** (use $\lvert K\rvert=\lvert J\rvert=4$, $\lvert H\rvert=16$) | — |

## 10. GAP verification

All runs used GAP 4.16.1 with `gap -q -b FILE.g` in `aletheia/r12_no`. Each run took well under 10 minutes.

| file | output | CPU | checks |
|---|---|---|---|
| `sanity.g` | `sanity.out` | 140 s | C1–C8: Lemma 3(a,b,d), the Lemma 3(c) control, Lemma 6 (complete module enumeration in dimensions 2–5), Lemma 27 (exponent 4 plus control) |
| `part2.g` | `part2.out` | 5.5 s | the §6 table; 2-generator groups with noncyclic $\Phi$ (3, 14 and 48 at orders 16, 32, 64); order-16 groups with $d\ge3$ |
| `verify_2.g` (**new**) | `verify_2.out` | 24 s | see below |

The new checks in `verify_2.g`, all with 0 failures:

| check | statement | cases |
|---|---|---|
| V1 | Lemma 3(c) for **every** exterior $g$ with $g^2\in\Phi(N)$, abelian groups included, orders 8–32 | 4,908 |
| V1 | the same at order 64 (sampled) | 8,940 |
| V1b | normality of $\Phi(N)[N,g]$ | 386 |
| V2 | Lemma 3(f) for every $m$, with the explicit inclusion $C_H(M)\subseteq\ker\phi_m$ | 48,149 |
| V3 | the corrected tensor step of Lemma 9 | 672 |
| V4 | the corrected good-pair quantifiers of Lemma 23 | 1,068 |
| V5 | the rank-two facts of Proposition 33 | |

Each check is accompanied by a control:
- V3: the scalar exception without additivity of $p$;
- V4: the unquantified version fails in 756 of 1,068 pairs.

`verify_1.g` and `verify_local.g` (the review's scripts) reproduce C8 and give the O3 counterexample of Remark 9.1.

**No witness is searched for, and no test group satisfies all witness hypotheses.**

## 11. Status

**Proved (modulo B1–B9 and the imported texts I1–I3):** every witness has order $\ge8192$ (Theorem 30).

**Fully re-proved here:** Lemmas 1–10, the corrected Lemma 9 tensor step, Lemma 16, Lemma 23 with the corrected quantifiers, Lemmas 24–25 with the branches separated, Lemmas 26–28, and §5's order-four data.

**Imported, not re-proved:**
- r9 §5 (I1);
- r10 Theorem 8 parts A–D (I2);
- r11 L9–L10 (I3).

Several further restatements are condensed: Lemmas 18, 20, 29a, 29b, Lemma 10, and Lemma 24 branch (α). They follow the cited accepted texts line by line, but intermediate computations are abbreviated.

**New, order-free (each assumes exterior involutions on every line):**
- Lemma 31;
- Lemma 32;
- Lemma 32a.

**New at order 8192:**
- **Proposition 33.** $d(N')=2$ forces $N'\simeq M'\simeq C_4^2$, $|J|=2$, $M'/J\simeq C_4\times C_2$, and non-elementary $D/N'$. It occurs only in O5.
- The exact class list O1–O5 above, with the H2.4 constraint added.

**Retracted from draft 1:**
- L6 transfers to O3 (false; Remark 9.1);
- "O2c / O3b allow $d(F)=2$" (false; Proposition 33);
- the inclusion direction in Lemma 3(c) (proof corrected) and in Theorem 14 (it is $2U\le2Y_M$);
- the unquantified generation claim in Lemma 23;
- the tensor deduction "three functionals sum to zero ⇒ tensors vanish" in Lemma 9. It is replaced by the additivity-of-$b$-and-$p$ argument.

**Not proved: nonexistence at order 8192.** Closing it needs:
1. layer-dimension versions of r11 L4–L17 for O1–O4, with $|K|$ and $|J|$ replaced by $\dim F/K$ and $\dim J/(J\cap K)$, and descent on $\Omega_1(Z(N)\cap F)$;
2. for O5 with $Y\simeq C_4\times C_2^5$, either a classification of dimension-6 modules or a direct bound $d(N)\le5$;
3. for O5 with $d(N)\in\{4,5\}$, $B\cap D\ne F$, so the identification $D/F\cong E$ is unavailable;
4. for O5-2 ($F\simeq C_4^2$), a replacement for B7, which no longer bounds the order.

No witness is claimed, and the question is **not** decided.

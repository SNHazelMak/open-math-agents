# L2p4 — verifier report 1

**Verdict: correct.** There are no fatal or serious findings, and only
cosmetic or fixable presentation points.

Claim checked: for every nonabelian finite $p$-group $P$,
$a_p(\operatorname{Aut}P)\ge a_p(P)$. I also checked these parts:

* the obstruction bounds (3) and (4);
* the gain formula (6);
* the strictness criteria (1), $h>r$, and $m>1$ (via $j=h$);
* the $\lambda$-extends special case;
* the odd-$p$ transfer (Section 4);
* the Section 5 exclusions: no abelian direct factor, and no class $\le2$ member on a nonconstant periodic orbit.

## Hand check of the proof (step by step)

1. **Section 1 (function-module set-up)** is sound. These parts check out:
   * The embedding $L\hookrightarrow R^r$ is equivariant: $(x\varphi(l))(t)=\pi(txl)$.
   * The kernel has no fixed vectors, so it is $0$.
   * The isomorphism $(R^r/L)^W\cong H^1(W,L)$ follows from the long exact sequence, since $R^r$ is coinduced and $L^W\to(R^r)^W$ is an isomorphism onto the constants.
   * $D$ kills constants because constants lie in $L$. $B$ kills constants because the constants of $R^h$ lie in $\operatorname{im}D$: the second embedding sends the fixed points of $R^r/L$ onto the constants.
   * The formula $Du(t)=\sum_aD_au(at)$ is correct for the right-translation action.

   I re-derived the solvability criterion for (2). The function $f_0(x)(t)=\beta(t,x)s$ is a solution in $R^r$ (scalar cocycle identity at $(t,x,y)$). With $v(t)=Df_0(t)(1)$, $Bv$ is constant with value $Us$. Both directions are correct, and the necessary direction uses only $BD=0$ and that both maps kill constants.

2. **Bound (3)** is sound. I checked these points:
   * $T$ is associative exactly by the cocycle identity, and $T/2T=k[W]^{op}$.
   * The operator dictionary respects composition. I verified $(BDu)(t)=\sum B_bD_au(abt)$ against $[b][a]=\pm[ab]$.
   * $\epsilon(C)=U$ holds because the unsigned product of the two coefficient sums is $\equiv0\bmod4$.
   * The $\mathbf Q$-dimension count gives $q|W|\le h|W|$.

3. **Bound (4)** is sound. These points check out:
   * The cocycle $xv_0-v_0$ is not a coboundary in $L$, because $M^W\subseteq L$.
   * $b=Du$ is a nonzero constant.
   * The extension $M\to R^r$ is equivariant.
   * The relation $D\psi\alpha=\beta b$ holds.
   * Every 2-cocycle in a coinduced module is a coboundary.

   The reversed pair also works, but one point needs justification that the text leaves implicit. $\epsilon$ is **not** multiplicative on $T$, but it is multiplicative modulo 2. Then $\epsilon(D_1)\equiv\epsilon(D_0)\epsilon(C_0)^{-1}\equiv0$, so $\overline{D_1}$ kills constants. The remaining checks hold:
   * $\overline{D_1}\,\overline{B_0}=0$;
   * $\operatorname{im}D\subseteq\ker\overline{B_0}$;
   * the new obstruction matrix is $\epsilon(I)=I_h$;
   * the necessary direction then forces $b=0$, a contradiction.

   (Fixable remark F2 below.)

4. **The consequence "$\operatorname{rank}U=h\Rightarrow j=h$"** is sound. $\widetilde BD_1=2V_1$, so $\widetilde B=V_1B_0$. Projection to the $h$ chosen rows is therefore injective on $\operatorname{im}B$, which contains the $j$-dimensional constants.

5. **Section 3** is sound. I checked each step:
   * Case $a=r$ uses central shifts along a character killing $Z(P)$.
   * $S\le M$ and $Z(N)[p]\le M$ follow from maximality.
   * In both choices of $L$ we have $L^W=S$ ($L\cap Z(P)$).
   * The cocycle $c(nt_x)=\lambda(n)s+f(x)$ satisfies the cocycle law exactly when (2) holds, with the same sign convention.
   * $c$ vanishes on $L$, so $g\mapsto c(g)g$ are automorphisms. They compose additively, commute with $I_M$, and $\dim I_M=a-r$.
   * The kernel of restriction is inflation, of dimension $\ell-r+h$.
   * The intersection $I_M\cap D_c$ is exactly the conjugations by $Z(N)[p]$, of dimension $\ell+e-r$. In the case $N=M$ all of $I_M\subseteq D_c$, by invariance of $\lambda$.
   * Hence the gain is $h-e-\operatorname{rank}U\ge0$.

   For (1) with $m$ characters:
   * The images add independently.
   * The intersection argument holds: a $P$-invariant homomorphism $N\to S$ has normal kernel, so if it kills $M$ it kills $N$.
   * The gain is $\ge h-r+m\max(0,r-h)$, and the $m>1$ criterion gives gain $\ge(m-1)r>0$.

   The $\lambda$-extends special case is also fine: $\beta=0$, so equality forces $h=0$ and $L$ is free of rank $r$.

6. **Section 4 (odd $p$)** is sound. I checked:
   * associativity of the $\zeta$-twisted ring under the additive cocycle identity;
   * $\zeta^i\equiv1+i\pi \pmod{\pi^2}$;
   * that the product of coefficient sums is $\equiv0 \pmod{\pi^2}$;
   * the locality / invertibility transfer;
   * the sign convention in (2) against $c(gg')=c(g)+gc(g')$.

7. **Section 5** is sound.
   * **Abelian direct factor.**
     * $S_H\le\Phi(H)$ holds.
     * The rank $a(H)$ is realised in $\operatorname{Aut}H$ by automorphisms trivial on $H/\Phi(H)$, in all three cases.
     * These commute with the shifts $H\to A[p]$ through $H/\Phi(H)$ and meet them trivially, giving $a(H)+d_Hs>a(H)+s$.
   * **Class two.**
     * Cyclic centre is handled by the verified L2p ($p=2$) and Lop2 §4 ($p$ odd, involution). I checked that this citation is accurate.
     * For noncyclic centre: $dr\le d+r$, so $d=r=2$ and $a=4$. In the $C_q^2$ structure of $P/Z(P)$, $x^q,y^q\in Z^p$, so $Z/Z^p$ is cyclic, a contradiction. Every step checks.

## Independent computations (all in this directory)

8. **One-step inequality, wider than the screen**
   ([L2p4_v1_lib.g](L2p4_v1_lib.g), drivers `L2p4_v1_{a..h}.g`, outputs `.out`).
   * **Method.**
     * $a(P)$ is computed exactly by centralizer recursion. I first checked this against brute-force subgroup-class enumeration on all groups of orders 16, 32, 27 and 81 ("rank sanity OK").
     * For $\operatorname{Aut}P$ I used `AutSucc`, a Sylow $p$-subgroup, and random greedy maximal elementary abelian subgroups, each checked with `IsElementaryAbelian`. An exact recursion was available as a fallback but was never needed.
   * **Coverage:** every nonabelian group of these orders:

     | order | groups |
     |---|---|
     | 64 | 256 |
     | 128 | 2313 (complete: $594+597+150+150+599+113+110$) |
     | 243, 729, 625, 3125, 2401, 16807 | 719 in total |

   * **Result:** no counterexample. Every log ends `SCREEN PASS`.
   * **New coverage beyond the screen:** order 128 for $p=2$, and $3^6$, $5^5$, $7^4$, $7^5$ for odd $p$.

9. **Direct test of the cohomological lemmas, independent of groups**
   ([L2p4_v1_lemma.py](L2p4_v1_lemma.py) → [out](L2p4_v1_lemma.out),
   [L2p4_v1_lemma4.py](L2p4_v1_lemma4.py) → [out](L2p4_v1_lemma4.out),
   [L2p4_v1_jh.py](L2p4_v1_jh.py) → [out](L2p4_v1_jh.out)).
   * **Setting:**
     * $W\in\{C_2,C_4,C_8,C_2^2,C_4\times C_2,C_2^3,D_8,Q_8,C_3,C_9,C_3^2,C_5\}$.
     * Random modules: sub-, quotient- and subquotient modules of free modules, $\Omega^1k$, $\Omega^2k$, and these plus trivial summands.
     * Random normalized scalar 2-cocycles.
   * **What was computed:**
     * $\operatorname{rank}U$, computed as $\dim$ of the image of $S\to H^2(W,L)$, $s\mapsto[\beta s]$;
     * $h=\dim H^1(W,L)$;
     * $j=\dim H^2(W,L)$.
   * **Results:**
     * **(3)** $\operatorname{rank}U\le h$: 408 tests, no violation. It is tight in 95 cases, including $(h,\operatorname{rank}U)=(3,2),(4,3),(5,3)$.
     * **(4)**, with $M=L\oplus k$ twisted by a non-coboundary and $\beta=\lambda\circ\alpha$ for random $\alpha\in Z^2(W,M)$: 400 tests (136 + 264), no violation of $\operatorname{rank}U\le h-1$. Nonzero ranks occur, e.g. $(3,1)$ and $(5,2)$.
       * The test discriminates: on the same $L$, random scalar cocycles not coming from $M$ exceed $h-1$ in 78 of 136 cases.
     * **$j=h$ consequence:** 158 cases with $\operatorname{rank}U=h>0$, all with $\dim H^2(W,L)=h$.

10. The author's check outputs are consistent: check3 gives 671 kernel tests, and check1/check2 agree on the 24 order-128 residues and their triples. The screen with mutant passed. I did not re-run the 2,310-group two-step enumeration. It is not used by the proof (the claim says so), so the computational statement remains conditional on the author's logs.

## Findings

1. **(cosmetic)** Section 2 says "odd determinant over $\mathbf Z_{(2)}$". $T$ is noncommutative, so a determinant is not defined. The intended argument should be stated instead: $T$ is local, because $2\in J(T)$ (Nakayama) and $T/2T=k[W]^{op}$ has a nilpotent augmentation ideal. Hence a square matrix over $T$ whose reduction is invertible is invertible. The conclusion is right.
2. **(fixable, exposition)** In the proof of (4), the claims that $\overline{D_1}$ kills constants and that the new obstruction matrix is $I_h$ need two facts:
   * $\epsilon$ is multiplicative only modulo $2$ (respectively $\pi$);
   * $\epsilon(D_1)\equiv\epsilon(D_0)\epsilon(C_0)^{-1}\equiv0$.

   Both are true but unstated. One sentence fixes it.
3. **(cosmetic)** The "necessary direction" is applied to the module $\operatorname{im}D\subseteq R^h$, with $s=b$ a constant of $R^h$, not an element of $L^W$. The proof of (2) covers this verbatim, but the text should say that the ambient is now $R^h$.
4. **(cosmetic)** Section 5 cites Lop2 §4 "which produces an involution" for odd-$p$ class two with cyclic centre. This is accurate. Lop2's strict growth for class $<p$ also covers all odd class-two cases directly.
5. **(scope)** The theorem is a genuine obstruction lemma: weak monotonicity of the $p$-rank along $p$-group Aut-edges, plus local strictness tests. It does not decide whether a nonconstant orbit of class $\ge3$ with constant rank exists, and the text says so. I know of no prior literature statement of $a_p(\operatorname{Aut}P)\ge a_p(P)$ in this generality, so this is not trivial or known as far as I can tell.

No fatal and no serious issues.

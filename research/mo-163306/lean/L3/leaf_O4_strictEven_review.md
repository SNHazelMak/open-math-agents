# Review: `L3/leaf_O4_strictEven_draft.md` (adversarial verifier)

**Verdict: ACCEPT as a split.** The draft does not close `leaf_O4_strictEven`
and does not claim to. Every strictEven sub-branch closure it does claim is
fully proved. The residual rows in §11 are correctly stated as open.

Notation as in the draft: $j=2$ (`imageN = 2`), $n=[D:FL]=ej/(4a)$, so
$n=1\iff 2a=e$; $k=[B\cap J:I]$.

## Closed strictEven sub-branches (verified)

1. **$n=1$ ($2a=e$), $k=1$** (§4 first paragraph + §3).
2. **$n=1$, $k=2$** (§4 $(2,2)$ analysis, (4)–(6), and §5).
3. **$n=1$, $e=8$** (hence $a=4$), for every $k$ (§10, using §3, §4–5, §7
   and §8).

There is also a restriction, not a closure: at any $n$, $k=1$ forces
$H=B$, $J=C$, $X=I$ (§4).

## Residual open strictEven rows (§11, $j=2$)

* $n=1$ ($a=e/2$), $e\ge16$, $k\ge4$.
* $n>1$ ($2a<e$), $k=1$, with $H=B$, $J=C$.
* $n>1$ ($2a<e$), $k\ge2$.

The $j=4$ rows belong to `leaf_O4_strictMixed` and are out of scope here.

## 1. Mechanical screen

I ran `lean/L3/leaf_O4_strictEven_check.g` with GAP 4.16.1 from
`research/mo-163306`. The output is in
`lean/L3/leaf_O4_strictEven_review_check.out`. Every assertion passed, and
every number matches the draft's table and text:

| Check | Output |
|---|---|
| Dependent operators | `[2,1,2]`, `[2,1,2]`, `[1,1,1]` |
| Independent operators | `[2,1,2]`, `[2,2,2]`, `[1,2,2]` |
| §7 fourth terms (both inversion bits, order 1024) | `[2,1,2]` |
| Cyclic control | `[4,4]` |
| Index-eight control | `[512,64,96,[[4,8,8],[8,4,4]]]` |
| Last-direction control | `[0,[4,4,4]]` and `[1,[8,4,8]]` |
| CD scan through order 64 | `[159,12,40,14]` |

The GAP models are controls and illustrations only; no closure depends on
them. The draft has no Lean file, so there is nothing to compile.

## 2. Citation audit

The draft cites only:

* the L2 O4 setup and strict-weight facts accepted in `L2/leaf_O4_review.md`:
  $m(P)=4m(D)$, $M=BD$, $H_{G_v}=J$, $K_{G_v}=C$, the fixed index is at
  least 4 outside the CD top, $[C:C_0]=2$, and the optimal-pair calculus;
* c4 H2.1 and H2.4–5, F8, F10, the descent convention F13, and c3 H6
  (exterior involutions; §1 also reproves this).

All of these are proved in `aletheia/CONTEXT.md`. None of the following is
used: H8.4, C8, CJ1, H4.3, H1.4, the r12 lemmas, the r13 unverified items,
lift-independence of the raw squares $b_v$, or $C_P(M)=Z(M)$.

## 3. Step-by-step check

**§1 setup.** I re-derived the following:

* $[T_0:I]=[C_1:I]=k$ and $[H:XB]=[J:XC]=k$;
* $C_B(C)=T_0$ and $C_C(B)=C_1$, from the optimal pairs $(HC,T_0)$ and $(X,BC)$;
* $[B,C]\le I$ and $[B,P]\le T$;
* $C_1\le C_0$, since $H\cap C\le M\cap N=D$;
* $W\le C$, since $C=C_P(J)$.

**§2.** I checked $Z_M=U$, $Z_N=W$ and $Z(D)=UW$. Presentation note:
$C_B(L)=I$ holds for $j=2$ at every $a\ge1$, not only for $a>1$. This does
not affect correctness.

**§3** ($E=\{b:[b,M]\le U\}$ does not project onto $V$). Valid.

**§4 ($k=1$).**
* $H=XB$ and $J=XC$, so $H'=X'=J'$. The rule "derived subgroup of the CD
  top" is intrinsic in all five groups and lies in $D$. Descent gives $H=B$
  and $J=C$.
* At $n=1$: $M=HL$ and $L\le C$, so $[B,M]\le[B,C]\le U$. This contradicts §3.

**§4 $(2,2)$ and §5.** Valid.
* (4) holds since $[L:X]=4$ and $[C_0:C_1]=2a/k$.
* $\ell^2\in X$ and $\rho=\mu$ follow from the fixed-index bound in $M$.
  $\mu\ne0$ follows from §3. The relations $2p=y$ and (5)–(6) follow.
* In §5, the comparison of $\Phi([J,G_v])$ is valid. It uses $[b,J]\le U$
  over $v_0$ and the fact that $J$ is even, so it fixes $U$.
* $y\in\Phi(\Phi(N))$ gives $\Phi(\Phi(M))=\Phi(\Phi(N))$ by order.
* The final descent through $\Phi(\Phi(G_v)\cap J)$ is valid, with the
  squeeze $\Phi(N)\le\Phi(G_v)\cap J\le\Phi(N)T_0$ and $[T_0,J]\le\langle y\rangle$.

**§7, used at $k=4$.**
* $T_0/U$ is not cyclic.
* In the plane case with $[B,P]\le T_0$, $[T_0,L]\le U$. This is the
  $\gamma_4$ descent: $\gamma_4(G_v)=\gamma_4(N)$ via augmentation powers
  and normal generation by weight-4 simple commutators, and
  $\gamma_4(P)=\gamma_4(N)$ because $P=BN$ acts on $B$ as $N$ does. Valid.

**§8** ($[S_M:U]=2$ is excluded for $j=2$, $I$ elementary, $k\le4$).
Checked in detail, including the $d_b$, $S\langle d_b\rangle$ step. Valid.
Together with §3, this gives $S_M=T$ in §10.

**§10 ($n=1$, $e=8$, so $a=k=4$, $T=T_0=S_M$, $I=U$).** Every step was
re-derived.

* **Initial facts.**
  * $d\mapsto[b,d]$ has kernel exactly $C_1$, by the fixed index $\ge4$ in
    $G_{bD}$ and $[C:C_1]=4$.
  * $[C,N]\le C_1$: $[C,F]\le C_1$ by the three-subgroup lemma. An odd $t$
    with $c^t\equiv cw$ would force $[B,w]\le\langle z\rangle$, which
    contradicts injectivity.
  * $[C,B]\le R$, since $t$, $J$, $F$ and $M$ all fix $[B,C]\le U$.
* **Operator setup.**
  * $A=L/XC_0$ has order 4, since $[C_0:C_1]=2$. $C_L(T)=XC_0$ by Dedekind
    applied to $L\cap HC$. The difference map is a faithful homomorphism
    into $\mathrm{Hom}(T/U,U)$, so $A$ is elementary.
  * $f(g)$ is odd because $[u,f(g)]=f(\zeta)=z$.
  * $h^2\in X$ and $n_h=\rho_q$, and the doubling relations hold.
* **Nonabelian quotient.**
  * (11) and (12), with $Z=\langle\zeta,\delta\rangle=[B,M,M]$, and
    $[C,G_v,G_v]=[C,N,N]=f(Z)$, hence $f(Z)\ne Z$.
  * $t$ fixes $A$ pointwise, because the difference images
    $\langle\zeta\rangle,\langle\delta\rangle,Z\le R$ are distinct. Then
    $\alpha T\le U$ and $t^2\in XC$. Here $t^2=f(g^2)\in f(H)=J$; the
    draft leaves this implicit.
  * Modulo $z$, $Y_b\equiv(\sigma_g\sigma_h+de_0)z_b$. I verified this
    including the $s=1$ relation $e_0=0$.
  * Hence $z\in Z$, $\alpha p,\alpha q\in Z$ and $Y_b\in Z$.
* **Abelian, non-elementary quotient.**
  * I verified $y=s\zeta$, $n_h=\rho_q=0$, $\delta=\zeta$, $\rho_p=sl$,
    $m_h=l$ and $Z=\langle\zeta,\epsilon\rangle$.
  * $t^2$ acts on $B$ as $ch^\eta$ with $c\in C-C_0$, because the even part
    is $E=DJ=FJ$, $F$ centralizes $B$, and $t^2\notin D$.
  * I re-expanded all three equations of (13).
  * $\sigma=1$ gives $Y_b=\eta(1+\tau)z_b$.
  * $\sigma=0$: from $P_1=\kappa\epsilon+D_1\zeta$ I get
    $d_b=\kappa m+D_1l$ (with $\kappa s=0$), and
    $Q_1=(\tau+D_1)\epsilon+E_1\zeta$ and $a_b=(\tau+D_1)m+(E_1+\tau s)l$.
    Substituting gives $\epsilon$-coefficient $(D_1(\tau+D_1)+\kappa E_1)l$.
    The $\zeta$-coefficient is $(D_1(\tau+D_1)+\kappa E_1)m+sD_1(1+\tau)l$,
    which matches $c\,z_b$.
  * So one of $Y_b=[b,c]$ and $Y_b+z_b=[b,cw]$ fails to be injective,
    a contradiction. Hence $z\in Z$.
  * Modulo $Z$, $Y_b\equiv d_bQ_1+\eta E_b$, which vanishes in both
    $\sigma$ cases.
* **Central coset test.**
  * $G_v/J=(N/J)\times\langle bJ\rangle$, with $N/J\cong M/H\cong L/X$.
  * $C_M([B,M])=C_M(T)=HC_0=HW$, transported by $f$ to $J\langle w_*\rangle$.
  * $C_{G_v}([C,G_v])/J=\{1,w_*,b,w_*b\}$.
  * The fixed indices on $C$ depend only on the $J$-coset, and the multiset
    is intrinsic.
  * The kernels $f(T)$ and $C_1$ are distinct and of index 2 in $C_0$.
  * Rank of $A_*+D_b$ on the basis $x,w,c$: the case analysis 2/3/2 is
    correct, given $Z\cap f(Z)=\langle z\rangle$.
  * Since $z_b$ runs over $Z-\{0\}$, the multiset varies with $v$, a
    contradiction.
  * Reuse clause:
    * $f(Z)\le W\cap C_1=R$.
    * If $f(Z)=Z$, the direction $z_b=d_*$ gives rank one. That violates
      the fixed-index bound.
    * Otherwise the main argument applies with $z$ replaced by the common
      line.
* **Elementary quotient.**
  * The three plane equations are correct ($g^2$, $[g,h]$, doubling, and
    $\rho_q=n_h$).
  * The surjectivity case analysis is correct. It gives $y=s\zeta$,
    $\delta=\zeta$, $[B,M,M]=\langle\zeta\rangle$,
    $[C,G_v,G_v]=\langle z\rangle$, $\zeta\in R$, and $\zeta\ne z$ by
    descent.
  * $s=1$, $r=0$: every hypothesis of §5 transfers. These are $N/J$
    elementary, $[b,J]\le U$ on $\ker l$, $[b,g]^2=\zeta$,
    $\Phi(M)\le\Phi(D)T$, $T^2=[T,J]=\langle\zeta\rangle$, and the
    $\Phi(\Phi(G_v)\cap J)$ squeeze.
  * $s=1$, $l$ and $r$ independent: $T=2B+U$ gives $\alpha T\le Z_1$. Then
    $t$ fixes $A$, and $t^2\in XC$ with $c\notin D$.
    * If some $\sigma_i=1$, then $Z=Z_1$ and $[C,b]=Z$, and the reuse
      clause applies with $z=f(\zeta)\in Z\cap f(Z)$.
    * If both $\sigma_i=0$: $\nu_q=A_1(l+r)+A_2r$ and $\nu_p+\nu_q=A_2l$,
      so $Y_b\equiv0\pmod z$. I verified the cancellation; it contradicts
      injectivity.
  * $s=0$:
    * $\mu_g=lq$, $\mu_h=lp$ and $\rho=0$.
    * $[[G_v,J],J]=[[N,J],J]\ni[b,g,h]=\zeta$.
    * $\gamma_3(M)\le\gamma_3(D)\langle\zeta\rangle$, via the
      three-subgroup lemma on $[D',B]$. Hence
      $\gamma_3(M)=\gamma_3(N)=K\ni\zeta,z$.
  * **Last direction:** I checked $[b_0,N,N]\le K$ in both sub-cases.
    * $t$ nontrivial on $T/U$: image equals kernel, and
      $\alpha^2b_0\in(t^2-1)T+\alpha U$.
    * $t$ trivial on $T/U$: from the cross-products,
      $\sigma_h\nu_p(b_0)+\sigma_g\nu_q(b_0)=0$.
    * The class-two argument modulo $K$ gives
      $\gamma_3(G_{b_0D})=K\le D$, and by orders this holds on every line.
      Nontrivial descent.

## 4. Issues (all minor, none affects a closure)

1. **§2 range note.** The statement "(2) for $a>1$" understates what is
   proved; for $j=2$, $C_B(L)=I$ holds at every $a$.
2. **Implicit justifications in §10:**
   * $t^2\in J$ in the nonabelian case. This holds because $g^2\in X\le H$
     and $f(H)=J$.
   * $C_1\le C_0$.
   * $c\in C-C_0$, because $t^2\notin D$.

   Each is a one-line check and is correct.
3. **§9 is not re-verified here and no closure relies on it.** Its
   "$f(R)=R$" descent uses a specific isomorphism $f$ rather than an
   intrinsic rule in the kernels. This is plausibly acceptable, since
   $M/R\cong N/R$ via $f$ and $R=\Omega_1Z(G_v)$ on the lines, but it
   departs from the letter of the descent convention. The $|P|$ lower
   bounds in §9 and the introduction also depend on §9.
   **Recommendation:** do not import the §9 centre restrictions, or the
   $2^{17}/2^{19}$ bounds, into the residual rows without a separate review.
4. **§6 and the $j=4$ rows** concern `strictMixed` and were not reviewed
   here.

## 5. Outcome for the skeleton

`leaf_O4_strictEven` can be split as follows.

The **closed** cases ($2a=e$, i.e. $n=1$):
* $k\in\{1,2\}$;
* $e=8$, any $k$.

The **open** cases:
* $2a=e$, $e\ge16$, $k\ge4$;
* $2a<e$, $k=1$ (with $H=B$, $J=C$);
* $2a<e$, $k\ge2$.

Restrictions that may be carried into the open rows: §3 (no supplement
acting through $U$), §7 (noncyclic $T_0/U$ at $n=1$, plus the plane
$L$-triviality), and §8 ($[S_M:U]\ne2$ for $I$ elementary, $k\le4$). §9 is
pending review.

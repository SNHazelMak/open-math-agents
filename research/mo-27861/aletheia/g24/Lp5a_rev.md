# Lp5a (revised) — the inner-centre inequality and the equality locus of L2p4

Status: **partial** (fully proved structural theorem (A)–(C), (E), (F);
it does **not** prove that the class-$\ge3$ equality locus is empty).

Revision notes (answering [Lp5a_ver1.md](Lp5a_ver1.md)): (A)–(C) are
unchanged. The old final reduction ("closing requires $E'C$ never
maximal") is **withdrawn** and replaced by the proved statements (E)–(F)
with the counter-checks `SmallGroup(64,32)`, `SmallGroup(128,52)`,
`SmallGroup(128,117)`. The L2p4 conditions at a **normal** maximum are
corrected to $\operatorname{rank}U=h-1\le r$, i.e. $h\le r+1$ (sharp:
`SmallGroup(64,46)`, `(128,117)`, `(729,92)`). $D_8$ is separated from
the class-$\ge3$ locus, $P=1$ is handled in (B)2, the Lean form is
qualified by $s=0$ (or uses $(d-s)r$), and all counts were re-run.

## Notation

For a finite group $X$ and a prime $p$: $a(X)$ is the $p$-rank (largest
$k$ with $C_p^k\le X$); for a $p$-group $X$, $r(X)=\dim\Omega_1(Z(X))$.
For a finite $p$-group $P$: $\Phi=\Phi(P)$, $V=P/\Phi$, $d=\dim V$,
$S=\Omega_1(Z(P))$, $r=r(P)=\dim S$, $\bar S=S\Phi/\Phi$, $s=\dim\bar S$,
$\operatorname{Inn}P\cong P/Z(P)$, and
$$Z_2^S=\{g\in P:[g,x]\in S\ \text{for all }x\in P\}.$$
$C$ denotes the group of central shifts of (A) Step 1, and
$$b(P)=a(P/Z(P))+(d-s)\,r-r(P/Z(P)).$$
The **equality locus** $\mathcal E$ is the set of finite $p$-groups $P$
of class $\ge3$ with $a(\operatorname{Aut}P)\le a(P)$ (by L2p4 then
$a(\operatorname{Aut}P)=a(P)$). Class $\le2$ groups (such as $D_8$) are
**not** in $\mathcal E$; they are excluded from periodic orbits
separately by [L2p4, Section 5].

## Claim

**Theorem (Lp5a).** Let $P$ be any finite $p$-group (any prime $p$).

**(A) Inner-centre inequality.**
$$a(\operatorname{Aut}P)+r(P/Z(P))\ \ge\ a(P/Z(P))+(d-s)\,r(P),$$
i.e. $a(\operatorname{Aut}P)\ge b(P)$. Moreover
$Z_2^S/Z(P)=\Omega_1(Z(P/Z(P)))$, so $r(P/Z(P))=\log_p|Z_2^S/Z(P)|$.
(The factor $d-s$ cannot be replaced by $d$ in general: for $C_2$,
$d=r=s=1$, $P/Z=1$, $\operatorname{Aut}C_2=1$, and $d\,r=1>0$.)

**(B) Equality locus.** Suppose $S\le\Phi(P)$ (i.e. $s=0$; true whenever
$P$ has no nontrivial abelian direct factor) and
$a(\operatorname{Aut}P)\le a(P)$. Put $\delta=a(P/Z(P))-a(P)+r\ (\ge0)$
and $\rho=\dim C_P(Z_2^S)\Phi/\Phi$. Then

1. $r(P/Z(P))\ \ge\ (d-1)\,r+\delta$;
2. $\rho\le1$, and if $\rho=1$ then $\delta=0$ and $r(P/Z(P))=(d-1)r$
   (for $P=1$ all of $d,r,\rho,\delta$ are $0$);
3. $\dim Z(P)\Phi/\Phi\le1$, i.e. $Z(P)\le\langle z\rangle\Phi(P)$ for one
   element $z$; if $Z(P)\not\le\Phi(P)$ then $\delta=0$,
   $r(P/Z(P))=(d-1)r$ and $C_P(Z_2^S)\le Z(P)\Phi(P)$;
4. $a(P/Z(P))\ge r(P/Z(P))\ge(d-1)r+\delta$, and hence $a(P)\ge d\,r$.

**(C) Orbit form.** If $P_0,P_1,\dots,P_n\cong P_0$ ($n\ge1$) are finite
$p$-groups with $P_{i+1}\cong\operatorname{Aut}P_i$ and the orbit is
nonconstant, then every $P_i$ is nontrivial, nonabelian, has $s_i=0$, and
satisfies 1–4 of (B). In particular
$\dim\Omega_1(Z_2(P_i)/Z(P_i))\ge (d_i-1)r_i+\delta_i\ge1$,
$Z(P_i)\le\langle z_i\rangle\Phi(P_i)$, and
$\dim C_{P_i}(Z_2^S(P_i))\Phi/\Phi\le1$.

**(D) Computation.** Conditional on GAP/SmallGroups: (A) holds, against
the actual automorphism group, for every nonabelian $p$-group with
$p$-group automorphism group among all 2-groups of order $\le128$
(2,310 groups) and the 28 nonabelian ids of order 729 listed in
`g22/Lpg3_ids.g` (a recorded list, not claimed to be the complete
census of order 729). Among these inputs the **only** group with
$a(\operatorname{Aut}P)\le a(P)$ is $D_8$, which has class 2. Hence
$\mathcal E$ is empty in these samples. Bound (A) alone exceeds $a(P)$
for 2,257 of the 2,310 2-groups and for 23 of the 28 groups of order
729. For exactly 172 of the 2-groups (A) is strict while the Lpg3
central-shift bound $(d-s)r$ alone is not.

**(E) The product $EC$ and its centralizer.** Let $E\le\operatorname{Inn}P$
be elementary abelian of dimension $a(P/Z(P))$ and $T\le P$ its preimage
($E=\{c_g:g\in T\}$). Then $E\supseteq C\cap\operatorname{Inn}P$, and
$EC$ is elementary abelian of dimension **exactly** $b(P)$. Further:

* every $\alpha\in\operatorname{Aut}P$ commuting with all $c_g$, $g\in T$,
  satisfies $g^{-1}\alpha(g)\in Z(P)$ for all $g\in T$;
* if $d>s$ and $r\ge1$, every $\alpha\in\operatorname{Aut}P$ of
  $p$-power order commuting with $C$ acts trivially on $S$ and on
  $V/\bar S$; in particular if $s=0$ and $P\ne1$ it acts trivially on $S$
  and on $V$.

**(F) What the product route does and does not give.** For every $E$ as
in (E), $EC$ is central in $C_{\operatorname{Aut}P}(EC)$, and the largest
elementary abelian subgroups of $\operatorname{Aut}P$ containing $EC$
have dimension $a\big(C_{\operatorname{Aut}P}(EC)\big)$. Hence

* $a(\operatorname{Aut}P)>a(P)$ holds **if** for **some** such $E$,
  $a(C_{\operatorname{Aut}P}(EC))\ge a(P)+1$; when $b(P)=a(P)$ this means
  that one element of order $p$ of $C_{\operatorname{Aut}P}(EC)$ lies
  outside $EC$; when $b(P)<a(P)$ it requires $a(P)-b(P)+1$ independent
  new directions (one is not enough);
* this criterion need not hold for every $E$, and "$EC$ is never a
  maximal elementary abelian subgroup" is **not** a consequence of
  strict growth: `SmallGroup(64,32)` (class 4, $|Z|=2$) has $b=a=4$,
  $a(\operatorname{Aut}P)=5$, and for the maximum $E$ with preimage
  $C_2^4$ one has $C_{\operatorname{Aut}P}(EC)=EC$ of order 16 (maximal,
  not maximum), while for the maximum $E$ with preimage $C_2\times D_8$
  the centralizer has $2$-rank 5. `SmallGroup(128,52)` ($|Z|=4$) behaves
  the same way;
* `SmallGroup(128,117)` has $b=2<a=3<a(\operatorname{Aut}P)=5$; here
  two new directions are needed, and they exist
  ($a(C_{\operatorname{Aut}P}(EC))=5$).

**L2p4 necessary conditions, corrected.** If $P\in\mathcal E$ then, in
the notation of [L2p4](../g23/L2p4_gen.md): $s=0$; $t(M)\le1$ and
$a\ge dr$ [Lpg3]; at every **nonnormal** maximum $M$, $m=1$ and
$\operatorname{rank}U=h\le r$; at every **normal** maximum $M$ and every
permitted kernel $L$, equality holds in (5), $\operatorname{rank}U=h-1$,
hence $h\le r+1$ (not $h\le r$). Together with (B)1–3 these are
**necessary** conditions only: `SmallGroup(64,32)` satisfies all of them
and still has $a(\operatorname{Aut}P)=5>4=a(P)$. The value $h=r+1$ with
equality in (5) occurs (e.g. `SmallGroup(64,46)`, `(128,117)`,
`(729,92)`, each with $r=1$, $h=2$, $\operatorname{rank}U=1$; none of
them is in $\mathcal E$).

## Proof

### (A)

*Step 1: central shifts.* Let
$F=\{f\in\operatorname{Hom}(V,S): f(\bar S)=0\}$, $\dim F=(d-s)r$.
For $f\in F$ put $\sigma_f(x)=x\,f(x\Phi)$. Each $\sigma_f$ is an
endomorphism, since $f$ takes central values. It is injective: $\sigma_f(x)=1$
forces $x\in S$, then $f(x\Phi)=0$ and $x=1$. So $\sigma_f\in\operatorname{Aut}P$.
Also $\sigma_f\sigma_g=\sigma_{f+g}$ because $g(x\Phi)\in S$ lies in
$\ker f$ after projection. The map $f\mapsto\sigma_f$ is injective
($\sigma_f=\sigma_{f'}$ gives $f(x\Phi)=f'(x\Phi)$ for all $x$). Hence
$C=\{\sigma_f\}$ is elementary abelian of dimension $(d-s)r$.

*Step 2: $C$ centralizes $\operatorname{Inn}P$.* We have
$\sigma_f c_g\sigma_f^{-1}=c_{\sigma_f(g)}=c_{g f(g\Phi)}=c_g$.

*Step 3: $C\cap\operatorname{Inn}P=\{c_g:g\in Z_2^S\}$.* If
$c_g=\sigma_f$, then $gxg^{-1}x^{-1}=f(x\Phi)\in S$ for all $x$, so
$g\in Z_2^S$. Conversely let $g\in Z_2^S$. The map
$\psi_g:x\mapsto gxg^{-1}x^{-1}$ takes central values, hence it is a
homomorphism:
$g(xy)g^{-1}(xy)^{-1}=(gxg^{-1})\,(gyg^{-1}y^{-1})\,x^{-1}=\psi_g(x)\psi_g(y)$.
Its target $S$ is elementary abelian, so $\psi_g$ kills $P'P^p=\Phi$, and
it kills $S$ because $S$ is central. Thus $\psi_g\in F$ and
$c_g=\sigma_{\psi_g}$. Since $c_g=1$ iff $g\in Z(P)$,
$K:=C\cap\operatorname{Inn}P\cong Z_2^S/Z(P)$.

*Step 4: $Z_2^S/Z(P)=\Omega_1(Z(P/Z(P)))$.* Write $[g,x]=gxg^{-1}x^{-1}$.
For $g$ in the preimage $Z_2(P)$ of $Z(P/Z)$ and fixed $x$, the map
$g\mapsto[g,x]$ is a homomorphism $Z_2(P)\to Z(P)$, because
$[gh,x]=g[h,x]g^{-1}[g,x]=[h,x][g,x]$ by centrality. Hence
$[g^p,x]=[g,x]^p$.
* If $g\in Z_2^S$, then $[g,P]\le S\le Z$, so $gZ\in Z(P/Z)$, and
  $[g^p,x]=[g,x]^p=1$ for all $x$, so $g^p\in Z$.
* Conversely, if $gZ\in Z(P/Z)$ and $g^p\in Z$, then
  $[g,x]^p=[g^p,x]=1$, so $[g,x]\in S$ for all $x$, i.e. $g\in Z_2^S$.

*Step 5.* Let $E\le\operatorname{Inn}P$ be elementary abelian with
$\dim E=a(P/Z)$. $K$ is elementary abelian (it lies in $C$) and central
in $\operatorname{Inn}P$ (Step 2), so $EK$ is elementary abelian; by
maximality of $\dim E$, $K\le E$. Since $E$ commutes with $C$, $EC$ is
elementary abelian and $E\cap C=K$. Hence
$$\dim EC=a(P/Z)+(d-s)r-\dim K=a(P/Z)+(d-s)r-r(P/Z)=b(P),$$
using Step 4. So $a(\operatorname{Aut}P)\ge b(P)$, which is (A); the
additive form avoids truncated subtraction.

### (B)

*$\delta\ge0$.* Let $M$ be a maximum elementary abelian subgroup of
$P$. Then $S\le M$ ($MS$ is elementary abelian) and $M\cap Z(P)=S$.
So $MZ/Z\cong M/S$ is elementary abelian of dimension $a(P)-r$ in $P/Z$,
and $a(P/Z)\ge a(P)-r$.

*1.* Put $s=0$ in (A). With $a(\operatorname{Aut}P)\le a(P)$ this gives
$a(P/Z)+dr-r(P/Z)\le a(P)$, i.e. $r(P/Z)\ge(d-1)r+\delta$.

*2.* If $P=1$ then $d=r=\rho=\delta=0$ and there is nothing to prove;
otherwise $r\ge1$ since a nontrivial $p$-group has nontrivial centre.
Let $R=C_P(Z_2^S)\Phi/\Phi$. The map $g\mapsto\psi_g$ is a group
homomorphism $Z_2^S\to\operatorname{Hom}(V,S)$ (Step 4 identity), with
kernel $Z(P)$. Every $\psi_g$ vanishes on $R$, because $\psi_g(x)=1$ for
$x\in C_P(Z_2^S)$ and $\psi_g$ kills $\Phi$. So $Z_2^S/Z$ embeds in
$\operatorname{Hom}(V/R,S)$, and $r(P/Z)\le(d-\rho)r$. With 1:
$(1-\rho)r\ge\delta\ge0$. Since $r\ge1$, $\rho\le1$; and $\rho=1$ forces
$\delta=0$ and then $r(P/Z)=(d-1)r$.

*3.* $Z(P)\le C_P(Z_2^S)$, so $\dim Z(P)\Phi/\Phi\le\rho\le1$. If
$Z(P)\not\le\Phi$ then $\rho=1$; by 2, $\delta=0$ and $r(P/Z)=(d-1)r$,
and $C_P(Z_2^S)\Phi=Z(P)\Phi$ since both have image dimension 1 and one
contains the other.

*4.* $\Omega_1(Z(P/Z))$ is elementary abelian in $P/Z$, so
$a(P/Z)\ge r(P/Z)$; with 1 and $a(P/Z)=a(P)-r+\delta$ this gives
$a(P)\ge dr$.

If $P$ has no nontrivial abelian direct factor then $S\le\Phi$: if
$z\in S\setminus\Phi$, some maximal subgroup $H$ misses $z$, and
$P=H\times\langle z\rangle$ [Lpg3 (B)].

### (C)

On a nonconstant periodic orbit of $p$-groups: every member is
nonabelian [P3, Section 1](../g14/P3_gen.md), hence $\ne1$ with $d_i\ge2$,
$r_i\ge1$; $a(\operatorname{Aut}P_i)\ge a(P_i)$ [L2p4, Sections 1–4], so
all $a(P_i)$ are equal (a weakly increasing integer on a cycle is
constant); no member has a nontrivial abelian direct factor
[L2p4, Section 5], so $s_i=0$. Hence (B) applies to each $P_i$, and
$\dim\Omega_1(Z_2(P_i)/Z(P_i))=r(P_i/Z(P_i))\ge(d_i-1)r_i\ge1$.

### (E)

$K\le E$ and $\dim EC=b(P)$ were shown in Step 5.

*Inner part.* $\alpha c_g\alpha^{-1}=c_{\alpha(g)}$, and
$c_{\alpha(g)}=c_g$ iff $g^{-1}\alpha(g)\in Z(P)$.

*Shift part.* $\alpha$ preserves $S$ and $\Phi$ (both characteristic);
write $\alpha_S=\alpha|_S$ and $\alpha_W$ for the induced map on
$W=V/\bar S$, so $F=\operatorname{Hom}(W,S)$. A direct computation gives
$\alpha\sigma_f\alpha^{-1}(x)=x\cdot\alpha_S\big(f(\alpha_W^{-1}(x\Phi))\big)$,
i.e. $\alpha\sigma_f\alpha^{-1}=\sigma_{\alpha_S f\alpha_W^{-1}}$. By
faithfulness (Step 1), $\alpha$ commutes with $C$ iff
$\alpha_S f=f\alpha_W$ for all $f\in\operatorname{Hom}(W,S)$. Take
$f=\varphi(\cdot)z$ with $\varphi\in W^*$, $z\in S$ (possible as $\dim
W=d-s\ge1$): $\varphi(w)\alpha_S(z)=\varphi(\alpha_Ww)\,z$. Choosing
$\varphi(w)=1$ shows every $z$ is an eigenvector of $\alpha_S$, so
$\alpha_S=\lambda\cdot\mathrm{id}$ ($r\ge1$), and then
$\varphi\circ\alpha_W=\lambda\varphi$ for all $\varphi$, so
$\alpha_W=\lambda\cdot\mathrm{id}$. If $\alpha$ has $p$-power order, so
does $\lambda\in\mathbf F_p^\times$, whose order divides $p-1$; hence
$\lambda=1$. If $s=0$ then $W=V$. ($d>s$ fails only when $P=S\Phi$, i.e.
$P=S$ is elementary abelian.)

### (F)

$EC\le Z(C_{\operatorname{Aut}P}(EC))$ since $EC$ is abelian. Any
elementary abelian $X\ge EC$ lies in $C_{\operatorname{Aut}P}(EC)$;
conversely a maximum elementary abelian $X_0$ of
$C_{\operatorname{Aut}P}(EC)$ satisfies $X_0EC$ elementary abelian
(central elementary factor), so $X_0\ge EC$. Hence the largest
elementary abelian subgroups containing $EC$ have dimension
$a(C_{\operatorname{Aut}P}(EC))$, and $a(\operatorname{Aut}P)\ge$ this.
The criterion follows; reaching $a(P)+1$ from $\dim EC=b(P)$ requires
$a(P)+1-b(P)$ further independent directions. The examples are
computational (check2 below).

*L2p4 conditions.* For a nonnormal maximum ($N\ne M$, $e=0$), equality
in (6) gives $\operatorname{rank}U=h$, and (1) gives $h\le r$ and $m=1$.
For a normal maximum ($N=M$, $e=1$), equality in (6) gives
$\operatorname{rank}U=h-1$; since $U$ is a $j\times r$ matrix,
$\operatorname{rank}U\le r$, so $h\le r+1$. The nonnormal $m$-test does
not apply. Necessity only; check3 below shows sharpness and check2 shows
non-sufficiency.

## Computational checks (actually run)

GAP 4.16.1, `timeout -s KILL 900 gap -q -b -o 8g`, null stdin; every
script reads `../screenlib.g`, runs `ScreenSelfTest()`, uses the trusted
`AutSucc` or `IsomorphismPcGroup(AutomorphismGroup(P))`, and the
helpers of [Lp5a_lib.g](Lp5a_lib.g) (exact $p$-rank `EaRank` by
centralizer recursion; `Lp5aData` computes $d,s,r,r(P/Z),a(P/Z),\rho$,
$\dim Z\Phi/\Phi$ and $Z_2^S$ from its definition, checking Step 4).
All four revision logs below end in `SCREEN PASS`.

* [Lp5a_rev_check1a.g](Lp5a_rev_check1a.g) → [out](Lp5a_rev_check1a.out):
  orders 8–64 and the 28 listed ids of order 729, (A) and (B) on the
  actual `AutSucc`; vacuous scans at 27, 81, 243, 125, 625 (no nonabelian
  group there has $p$-group Aut).
* [Lp5a_rev_check1b.g](Lp5a_rev_check1b.g) → [out](Lp5a_rev_check1b.out):
  order 128, all 2,062 nonabelian listed ids; source invariants for every
  id, and the actual `AutSucc` rank for the 40 ids with $b\le a$ (the
  only possible equality cases; on all others (A) already gives
  $a(\operatorname{Aut}P)\ge b>a$).
* [Lp5a_rev_check2.g](Lp5a_rev_check2.g) → [out](Lp5a_rev_check2.out):
  for 64#32, 128#52, 128#117 builds $C$ (checked $|C|=p^{dr}$) and $EC$
  for every class of maximum $E$ in a pc image of the actual
  $\operatorname{Aut}P$; checks $|EC|=p^b$ exactly, maximality,
  $a(C_{\operatorname{Aut}P}(EC))$, and verifies (E) on **every** element
  of each centralizer (trivial on $V$ and $S$, displacement on $T$ in
  $Z(P)$). Also the $C_2$ example for the $s$-qualification.
* [Lp5a_rev_check3.g](Lp5a_rev_check3.g) → [out](Lp5a_rev_check3.out):
  L2p4 quantities at maxima of 64#32, 128#52, 128#117, 64#46, 729#92,
  729#46. For a normal maximum and each permitted kernel $L$: $d_1$ =
  log-order of automorphisms fixing $L$ pointwise and inducing $1$ on
  $P/L$, $d_0$ for those also fixing $M$; $h=d_0-\dim L+r$,
  $\operatorname{rank}U=r-(d_1-d_0)$ (L2p4 Section 3). Screens fail if
  (6) is violated or an equality case has $h>r+1$.

**Results (D).**

| order | nonabelian tested | (A) strict ($b>a$) | $(d-s)r>a$ | strict by (A) only | $a(\mathrm{Aut})\le a$ |
|---|---|---|---|---|---|
| 8 | 1 | 0 | 0 | 0 | $D_8$ (class 2, $\notin\mathcal E$) |
| 16 | 7 | 6 | 4 | 2 | none |
| 32 | 33 | 30 | 24 | 6 | none |
| 64 | 207 | 199 | 172 | 27 | none |
| 128 (list positions 1–700) | 697 | 663 | 589 | 74 | none (34 checked) |
| 128 (701–1400) | 699 | 693 | 634 | 59 | none (6 checked) |
| 128 (1401–end) | 666 | 666 | 662 | 4 | none |
| **2-groups total** | **2,310** | **2,257** | **2,085** | **172** | $\{D_8\}$ |
| 729 (28 listed) | 28 | 23 | 23 | 0 | none |

$D_8$: $(d,r,s,a,a(P/Z),r(P/Z),\delta,\rho)=(2,1,0,2,2,2,1,0)$, so (B)1
is sharp there.

**Results (E)/(F)** (check2):

| group | class, $\lvert Z\rvert$ | $(d,r,a,a(P/Z),r(P/Z),\delta,\rho)$ | $b$ | $a(\mathrm{Aut})$ | per maximum $E$: preimage, $\lvert C(EC)\rvert$, maximal?, $a(C(EC))$ |
|---|---|---|---|---|---|
| 64#32 | 4, 2 | (2,1,4,3,1,0,1) | 4 | 5 | $C_2^4$, 16, **yes**, 4; $C_2\times D_8$, 32, no, 5 |
| 128#52 | 4, 4 | (2,1,4,3,1,0,1) | 4 | 5 | $C_4\times C_2^3$, 32, **yes**, 4; $C_2\times(C_8{:}C_2)$, 64, no, 5 |
| 128#117 | 4, 4 | (2,1,3,2,2,0,0) | 2 | 5 | $C_4\times C_2^2$, 1024, no, 5 |
| $C_2$ | — | $d=r=s=1$, $P/Z=1$ | 0 | 0 | unqualified $dr$ bound would be 1 |

(E) held on every centralizing automorphism tested.

**Results (L2p4 conditions)** (check3; all maxima normal):

| group | $r$ | $t$ | per kernel $[h,\operatorname{rank}U,\ h-1-\operatorname{rank}U]$ |
|---|---|---|---|
| 64#32 | 1 | 1 | [1,0,0] |
| 128#52 | 1 | 1 | [1,0,0] |
| 128#117 | 1 | 0 | [1,0,0], [2,1,0], [2,1,0] |
| 64#46 | 1 | 0 | [2,1,0] |
| 729#92 | 1 | 0 | [2,1,0] |
| 729#46 | 1 | 0 | [3,1,1] ×4 |

So 64#32 and 128#52 pass every listed necessary test (equality in (5),
$t\le1$, $a\ge dr$, (B)1–3) yet have strict growth; $h=r+1$ occurs with
equality in (5); 729#46 has $h=r+2$, but there (5) is strict.

Earlier logs (`Lp5a_check1..5`, verifier runs `Lp5a_ver1_*`) agree;
`Lp5a_check2_1.out` was an incomplete (timed-out) run, superseded by
`Lp5a_check5_0` and by check1b above.

## Relevance

* (A) is a uniform lower bound combining the inner group (via the full
  rank $a(P/Z)$) and the central shifts, with overlap measured exactly by
  $r(P/Z)$. Lean form (no truncated subtraction):
  `a (MulAut P) + r (P ⧸ center P) ≥ a (P ⧸ center P) + (d - s) * r`;
  under the hypothesis $s=0$ (`Ω₁(center P) ≤ frattini P`) the right side
  is `a (P ⧸ center P) + d * r`. Without the hypothesis the $d\,r$
  version is false ($C_2$).
* (B)/(C) add to the L2p4/Lpg3 necessary conditions on $\mathcal E$ and on
  orbit members: large $\Omega_1$ of the second centre, $Z(P)$ in $\Phi$
  up to one cyclic factor, $C_P(Z_2^S)$ almost in $\Phi$.
* The corrected route to closing $\mathcal E$: show that for each
  $P\in\mathcal E$ there is **one** maximum $E$ with
  $a(C_{\operatorname{Aut}P}(EC))\ge a(P)+1$ (this needs
  $a(P)-b(P)+1$ new directions; by (E) these are $p$-automorphisms
  trivial on $V$ and $S$ moving $T$ only inside $Z(P)$). This is
  sufficient, not shown necessary, and it may fail for a particular $E$
  even when strict growth holds (64#32). Other subgroups or orbit
  obstructions may be needed. The theorem does **not** prove
  $\mathcal E=\emptyset$.

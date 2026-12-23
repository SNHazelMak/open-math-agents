# Lp5a — the inner-centre inequality and the equality locus of L2p4

Status: **partial** (fully proved structural theorem; it does **not**
prove that the equality locus E is empty).

## Notation

For a finite group $X$ and a prime $p$: $a(X)$ is the $p$-rank (largest
$k$ with $C_p^k\le X$); for a $p$-group $X$, $r(X)=\dim\Omega_1(Z(X))$.
For a finite $p$-group $P$: $\Phi=\Phi(P)$, $V=P/\Phi$, $d=\dim V$,
$S=\Omega_1(Z(P))$, $r=r(P)=\dim S$, $s=\dim S\Phi/\Phi$,
$\operatorname{Inn}P\cong P/Z(P)$, and

$$Z_2^S=\{g\in P:[g,x]\in S\ \text{for all }x\in P\}.$$

## Claim

**Theorem (Lp5a).** Let $P$ be any finite $p$-group (any prime $p$).

**(A) Inner-centre inequality.**
$$a(\operatorname{Aut}P)\ \ge\ a(P/Z(P))+(d-s)\,r(P)-r(P/Z(P)).$$
Moreover $Z_2^S/Z(P)=\Omega_1(Z(P/Z(P)))$, so $r(P/Z(P))=\log_p|Z_2^S/Z(P)|$.

**(B) Equality locus.** Suppose $S\le\Phi(P)$ (true whenever $P$ has no
nontrivial abelian direct factor) and $a(\operatorname{Aut}P)\le a(P)$.
Put $\delta=a(P/Z(P))-a(P)+r\ (\ge0)$ and
$\rho=\dim C_P(Z_2^S)\Phi/\Phi$. Then

1. $r(P/Z(P))\ \ge\ (d-1)\,r+\delta$;
2. $\rho\le1$, and if $\rho=1$ then $\delta=0$ and $r(P/Z(P))=(d-1)r$;
3. $\dim Z(P)\Phi/\Phi\le1$, i.e. $Z(P)\le\langle z\rangle\Phi(P)$ for one
   element $z$; if $Z(P)\not\le\Phi(P)$ then $\delta=0$,
   $r(P/Z(P))=(d-1)r$ and $C_P(Z_2^S)\le Z(P)\Phi(P)$;
4. $a(P/Z(P))\ge r(P/Z(P))\ge(d-1)r+\delta$, and hence $a(P)\ge d\,r$.
   This recovers the Lpg3 bound.

**(C) Orbit form.** If $P_0,P_1,\dots,P_n\cong P_0$ ($n\ge1$) are finite
$p$-groups with $P_{i+1}\cong\operatorname{Aut}P_i$ and the orbit is
nonconstant, then every $P_i$ satisfies 1–4 of (B). In particular every
member has $\dim\Omega_1(Z_2(P_i)/Z(P_i))\ge (d_i-1)r_i+\delta_i\ge1$,
$Z(P_i)\le\langle z_i\rangle\Phi(P_i)$, and $C_{P_i}(Z_2^S(P_i))$ lies in
$\Phi(P_i)$ up to one cyclic factor. Any member violating one of these is
"strict", and then False.

**(D) Computation.** Conditional on GAP/SmallGroups, (A) holds for every
nonabelian $p$-group with $p$-group automorphism group among: all 2-groups
of order $\le128$ (2,310 groups) and the 28 listed groups of order 729
(see the output summary). The equality locus $E$ restricted to these
groups is $\{D_8\}$. $D_8$ has class 2, so **no group of class $\ge3$
in this range lies in $E$**. Bound (A) alone is strict, i.e. exceeds
$a(P)$, for 2,257 of the 2,310 2-groups and for 23 of the 28 groups of
order 729. In at least 113 of these 2-groups the Lpg3 central-shift
bound $(d-s)r$ alone is not strict.

## Proof

### (A)

*Step 1: central shifts.* Let
$F=\{f\in\operatorname{Hom}(V,S): f(S\Phi/\Phi)=0\}$, $\dim F=(d-s)r$.
For $f\in F$ put $\sigma_f(x)=x\,f(x\Phi)$. Each $\sigma_f$ is an
endomorphism, since $f$ takes central values. It is injective: $\sigma_f(x)=1$
forces $x\in S$, then $f(x\Phi)=0$ and $x=1$. So $\sigma_f\in\operatorname{Aut}P$.
Also $\sigma_f\sigma_g=\sigma_{f+g}$ because $g(x\Phi)\in S$ lies in
$\ker f$ after projection. Hence $C=\{\sigma_f\}$ is elementary abelian
of dimension $(d-s)r$. This is [Lpg3, proof of (A)](../g22/Lpg3_gen.md).

*Step 2: $C$ centralizes $\operatorname{Inn}P$.* We have
$\sigma_f c_g\sigma_f^{-1}=c_{\sigma_f(g)}=c_{g f(g\Phi)}=c_g$.

*Step 3: $C\cap\operatorname{Inn}P=\{c_g:g\in Z_2^S\}$.* First suppose
$c_g=\sigma_f$. Then $gxg^{-1}x^{-1}=f(x\Phi)\in S$ for all $x$, so
$g\in Z_2^S$. Conversely let $g\in Z_2^S$. The map
$\psi_g:x\mapsto gxg^{-1}x^{-1}$ takes central values, hence it is a
homomorphism:
$g(xy)g^{-1}(xy)^{-1}=(gxg^{-1})\,(gyg^{-1}y^{-1})\,x^{-1}=\psi_g(x)\psi_g(y)$.
Its target $S$ is elementary abelian, so $\psi_g$ kills $P'P^p=\Phi$, and
it kills $S$ because $S$ is central. Thus $\psi_g\in F$ and
$c_g=\sigma_{\psi_g}$. Since $c_g=1$ iff $g\in Z(P)$, we get
$C\cap\operatorname{Inn}P\cong Z_2^S/Z(P)$.

*Step 4: $Z_2^S/Z(P)=\Omega_1(Z(P/Z(P)))$.* Write $[g,x]=gxg^{-1}x^{-1}$.
For $g$ in the preimage $Z_2(P)$ of $Z(P/Z)$ and fixed $x$, the map
$g\mapsto[g,x]$ is a homomorphism $Z_2(P)\to Z(P)$, because
$[gh,x]=g[h,x]g^{-1}[g,x]=[h,x][g,x]$ by centrality. Hence
$[g^p,x]=[g,x]^p$.
* If $g\in Z_2^S$, then $[g,P]\le S\le Z$, so $gZ\in Z(P/Z)$, and
  $[g^p,x]=[g,x]^p=1$ for all $x$, so $g^p\in Z$.
* Conversely, if $gZ\in Z(P/Z)$ and $g^p\in Z$, then
  $[g,x]^p=[g^p,x]=1$, so $[g,x]\in S$ for all $x$, i.e. $g\in Z_2^S$.

*Step 5: the elementary subgroup.* Let $E\le\operatorname{Inn}P$ be
elementary abelian with $\dim E=a(\operatorname{Inn}P)=a(P/Z(P))$.
$K:=C\cap\operatorname{Inn}P$ is elementary abelian (it lies in $C$) and
central in $\operatorname{Inn}P$ (it lies in $C$, Step 2). So $E'=EK$ is
elementary abelian of dimension $\ge a(P/Z)$, and $E'\supseteq K$.
Since $E'\le\operatorname{Inn}P$ commutes with $C$, $E'C$ is
elementary abelian, and $E'\cap C=K$. Hence
$$\dim E'C=\dim E'+(d-s)r-\dim K\ \ge\ a(P/Z)+(d-s)r-r(P/Z),$$
using Step 4 for $\dim K=r(P/Z)$. This proves (A).

### (B)

*$\delta\ge0$.* Let $M$ be a maximum elementary abelian subgroup of
$P$. Then $S\le M$, since $MS$ is elementary abelian and $M$ is maximum.
Also $M\cap Z(P)=S$, since $M\cap Z(P)$ is elementary and central. So
$MZ/Z\cong M/S$ is elementary abelian of dimension $a(P)-r$ in $P/Z$.
Hence $a(P/Z)\ge a(P)-r$.

*1.* Put $s=0$ in (A). With $a(\operatorname{Aut}P)\le a(P)$ this gives
$a(P/Z)+dr-r(P/Z)\le a(P)$, i.e. $r(P/Z)\ge dr-a(P)+a(P/Z)=(d-1)r+\delta$.

*2.* Let $R=C_P(Z_2^S)\Phi/\Phi$. The map $g\mapsto\psi_g$ is a group
homomorphism $Z_2^S\to\operatorname{Hom}(V,S)$: we have
$[gh,x]=g[h,x]g^{-1}[g,x]=[h,x][g,x]$ by centrality. Its kernel is
$Z(P)$. Every $\psi_g$ vanishes on $R$, because
$\psi_g(x)=[g,x]=1$ for $x\in C_P(Z_2^S)$, and $\psi_g$ kills $\Phi$.
So $Z_2^S/Z$ embeds in $\operatorname{Hom}(V/R,S)$, and
$r(P/Z)\le(d-\rho)r$. With 1: $(d-\rho)r\ge(d-1)r+\delta$, i.e.
$(1-\rho)r\ge\delta\ge0$. Since $r\ge1$, this gives $\rho\le1$; and
$\rho=1$ forces $\delta=0$ and then $r(P/Z)=(d-1)r$.

*3.* $Z(P)\le C_P(Z_2^S)$, so $\dim Z(P)\Phi/\Phi\le\rho\le1$. If
$Z(P)\not\le\Phi$ then $\rho=1$; by 2, $\delta=0$ and $r(P/Z)=(d-1)r$,
and $C_P(Z_2^S)\Phi=Z(P)\Phi$ since both have the same image dimension 1
and one contains the other.

*4.* $\Omega_1(Z(P/Z))$ is an elementary abelian subgroup of $P/Z$, so
$a(P/Z)\ge r(P/Z)$, and 1 gives the second inequality. Substituting
$a(P/Z)=a(P)-r+\delta$ gives $a(P)-r+\delta\ge(d-1)r+\delta$, i.e.
$a(P)\ge dr$.

The hypothesis $S\le\Phi$ follows from having no abelian direct factor.
If $z\in S\setminus\Phi$, some maximal subgroup $H$ misses $z$, and
$P=H\times\langle z\rangle$ [Lpg3 (B)].

### (C)

On a nonconstant periodic orbit of $p$-groups:
* every member is nonabelian [P3, Section 1](../g14/P3_gen.md);
* $a(\operatorname{Aut}P_i)\ge a(P_i)$ [L2p4, Sections 1–4], so all
  $a(P_i)$ are equal ("a weakly increasing integer on a cycle is constant");
* no member has a nontrivial abelian direct factor [L2p4, Section 5],
  so $S_i\le\Phi(P_i)$.

Hence each $P_i$ satisfies the hypotheses of (B). The quantity
$\dim\Omega_1(Z_2(P_i)/Z(P_i))$ is at least $r(P_i/Z(P_i))$, which is
$\ge(d_i-1)r_i\ge1$ because $d_i\ge2$ for a nonabelian group. If any
member violates 1–3, then $a(P_{i+1})>a(P_i)$, contradicting constancy.

## Computational checks (actually run)

GAP 4.16.1, `timeout -s KILL 900 gap -q -b -o 8g`, null stdin; every
script reads `../screenlib.g`, runs `ScreenSelfTest()`, and uses the
trusted `AutSucc`.

* [Lp5a_lib.g](Lp5a_lib.g) contains three functions.
  * `EaRank(G,p,target)` is an exact $p$-rank by centralizer recursion
    (as in L2p4_check1, generalized to all $p$). It exits early once
    `target` is reached; a returned value below `target` is exact.
  * `Lp5aData` computes $d,s,r,r(P/Z),a(P/Z)$. It computes $Z_2^S$
    **directly from its definition** and checks Step 4
    ($c=r(P/Z)$). It also computes $\rho$ and $\dim Z\Phi/\Phi$.
  * `Lp5aTest` checks a group. It fails the screen if $a(P/Z)<a(P)-r$,
    if $\log_p|Z_2^S/Z|\ne r(P/Z)$, or if $a(\operatorname{Aut}P)$ is
    below the bound (A); here $a(\operatorname{Aut}P)$ is computed on
    the actual `AutSucc(P)` with target $\max(\text{bound},a+1)$. At
    every equality member with $s=0$ it also checks (B)1–3.
* [Lp5a_check1.g](Lp5a_check1.g) → [out](Lp5a_check1.out): 2-groups of
  orders 8–64 from `../g22/Lpg3_ids.g` (all with 2-group Aut).
* `Lp5a_check2_0/1/2.g` → `.out`: order 128, IDs split in three chunks.
  `Lp5a_check2.g` is the unsplit run, kept only if it finished.
* [Lp5a_check3.g](Lp5a_check3.g) → [out](Lp5a_check3.out) scans orders
  27, 81, 243, 125 and 625: no nonabelian group there has a $p$-group
  Aut, so the scan is vacuous. This is consistent with the known bounds.
* [Lp5a_check4.g](Lp5a_check4.g) → [out](Lp5a_check4.out): the 28
  listed groups of order 729 with 3-group Aut.

**Results** (all logs end in `SCREEN PASS`; no `SCREEN FAIL`):

| order | nonabelian tested | (A) strict ($>a$) | $(d-s)r>a$ | strict by (A) only | equality ($a(\mathrm{Aut})\le a$) |
|---|---|---|---|---|---|
| 8 | 1 | 0 | 0 | 0 | $D_8$ (class 2) |
| 16 | 7 | 6 | 4 | 2 | none |
| 32 | 33 | 30 | 24 | 6 | none |
| 64 | 207 | 199 | 172 | 27 | none |
| 128 (IDs 1–700 of list) | 697 | 663 | 589 | 74 | none |
| 128 (701–1400, `Lp5a_check5_0`) | 699 | 693 | n/r | n/r | none |
| 128 (1401–2066, `Lp5a_check2_2`) | 666 | 666 | 662 | 4 | none |
| 729 (28 listed) | 28 | 23 | 23 | 0 | none |

* Total: 2,310 nonabelian 2-groups. This matches the L2p4 count, and
  (A) was confirmed on every one against the actual `AutSucc` group.
* (A) alone is strict for 2,257 of them, and the equality locus is
  $\{D_8\}$. $D_8$ satisfies (B)1–3 with $\delta=1$, $r(P/Z)=2=(d-1)r+\delta$,
  $\rho=0$; this shows (B)1 is sharp.
* `Lp5a_check2_1.out` timed out on the shared machine (only `SELFTEST OK`).
  Its range was rerun verbosely as `Lp5a_check5_0`, which completed.
  `Lp5a_check5_1` duplicates `Lp5a_check2_2` as a backup.
* At order 729 all 28 groups have $s=0$, consistent with Lpg3 (B).

## Relevance

* (A) is a new uniform lower bound that combines **both** parts of
  $\operatorname{Aut}P$ visible from below: the inner group $P/Z(P)$ (via its full
  $p$-rank, not only $M/S$) and the central shifts. The overlap is
  measured *exactly* by the inner-centre rank $r(P/Z(P))$ (Steps 3–4).
* (B) sharpens the known description of the equality locus $E$ of
  L2p4 (rank constancy). Before, the conditions were $s=0$,
  $t(M)\le1$, $a\ge dr$, $h\le r$, $m\le1$. Now $E$ also requires:
  * the second centre has large elementary bottom,
    $r(P/Z)\ge(d-1)r+\delta$;
  * the excess $\delta$ of $a(P/Z)$ over $a(P)-r$ is paid for
    one-for-one by $r(P/Z)$;
  * $Z(P)$ lies in $\Phi(P)$ up to one cyclic factor;
  * the centralizer of $Z_2^S$ is almost inside $\Phi$.

  All of these are invariants that are easy to formalize (subgroups,
  ranks, and an explicit commuting family of automorphisms). They are
  suitable as Lean lemmas `a (MulAut P) ≥ a (P ⧸ center P) + d*r - r(P ⧸ center P)`.
* Computationally the class-$\ge3$ part of $E$ is empty through order 128
  (and in the order-729 list). The theorem does **not** prove $E=\emptyset$
  in general; the residual open case is exactly the set of class-$\ge3$
  groups satisfying (B)1–3 together with the L2p4 conditions
  ($h\le r$, $m\le1$, equality in (5)) at every maximum $M$. Closing L_two/L_odd
  requires an additional automorphism of order $p$ centralizing $E'C$
  (equivalently: showing $E'C$ is never a maximal elementary abelian
  subgroup of $\operatorname{Aut}P$ when $P$ has class $\ge3$); by Step 2
  such an automorphism must act trivially on $V$ and on $S$ and move each
  element of the preimage of $E'$ only by central elements.



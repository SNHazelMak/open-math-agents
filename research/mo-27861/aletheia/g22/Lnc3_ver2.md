# Lnc3_rev — verifier report 2 (independent)

**Verdict: correct.** I checked every proof step by hand. I also recomputed all
three numerical claims with new code that avoids the earlier verification
pipeline: it does not use `AllHomomorphismClasses`, the coset-stabiliser
chain, or `AutomorphismGroup(P)`. Every table entry matched exactly. I found no
fatal or serious problems.

## Hand checks

* **(7) and the telescoping argument.** The first projection
  $T_Q(P)\to Q$ is onto, because $(\pi(y),c_y)$ is a lift of $\pi(y)$.
  Its kernel is $1\times R$. Hence $|T|/|P|=|R|/|N|$. Around a periodic
  orbit the product of these ratios is 1, so some edge has $\rho\le 1$.
* **(8).** Write $s(x)n=\alpha_x(n)s(x)$. Then
  $\psi_q(ns(x)\,ms(y))=n\alpha_x(m)s(qxyq^{-1})$, while
  $\psi_q(ns(x))\psi_q(ms(y))=n\alpha_{qxq^{-1}}(m)s(qxyq^{-1})$. So
  $\psi_q$ is an endomorphism iff $\alpha([q,x])=1$ for all $x$. The
  commutators $[q,x]$ generate $Q'$, so if $\alpha(Q')\ne1$ then some
  $\psi_q$ fails. This step is now stated correctly.
* **Structure of $B_j$ and claim (2).** For each $j$:
  * $B_j'=\langle a^2\rangle$ and $Z(B_j)=\langle a^4\rangle$.
  * $B_j/Z\cong D_8$.
  * Any surjection onto a group of order 8 has kernel $Z$. Such
    surjections modulo $\operatorname{Inn}(\operatorname{Aut}D_8)$
    therefore form an $\operatorname{Out}(D_8)$-torsor, which gives 2 classes.
  * $\alpha(Q')$ is the image of $\langle a^2\rangle$, which has order 2.
* **Algebraic proof of (3).**
  * The restriction kernel is $\operatorname{Hom}(Q,Z(N))$, of order
    $|\operatorname{Hom}(C_2^2,C_2)|=4$.
  * $\tau=c_t$ lies in the image of restriction.
  * For $\sigma$, take $d(x)=r^{e(x)}$. I verified the cocycle identity
    case by case over $e(x),e(y)\in\{0,1\}$.
  * I also verified $[\sigma,\sigma^i\tau]=\sigma\cdot\sigma^i\tau\sigma^{-1}\tau\sigma^{-i}=\sigma^2=c_r$,
    using $\tau\sigma\tau=\sigma^{-1}$.
  * The cocycle identity plus the twisted equivariance
    $\beta\alpha_x\beta^{-1}=c_{d(x)}\alpha_x$ for all $x$ is equivalent
    to $ns(x)\mapsto\beta(n)d(x)s(x)$ being a homomorphism.
  * Restriction is therefore onto $\operatorname{Aut}N$, and $|R|=4\cdot8=32$.
* **Split census definition.** $R$ is invariant under
  $\operatorname{Aut}N$-conjugation of $\alpha$, and the GAP
  right-action convention only inverts the action. So counting actions
  modulo $\operatorname{Aut}N$ is well defined.
* **Arithmetic.**
  * Table (1): $17+423+61+2136=2637$ in total, and $17+406+61+2051=2535$
    with class exactly 3.
  * Table (5): the column sums are 146, 193, 123, 48 and the total is 510.
  * Table (6): the column sums are 96, 176, 16 and the total is 288.

## Independent computations (this folder, `Lnc3_v2_*`)

* `Lnc3_v2_lib.g` works as follows.
  * It computes $\operatorname{Aut}N$ by brute force over generator
    images, as permutations of $N$'s element list.
  * It enumerates homomorphisms $Q\to\operatorname{Aut}N$ by hand. It
    takes conjugacy-class representatives $x$ for the first generator,
    then the $C(x)$-orbits of the second generator $y$ satisfying the fp
    relators of $Q$. It keeps those with $[x,y]\ne1$, which is equivalent
    to $\alpha(Q')\ne1$ because $Q$ is 2-generated.
  * It counts $|R|$ as a sum over complements
    $g\mapsto d_g s(g)$ of the number of $\beta$ satisfying
    $\beta\gamma_g\beta^{-1}=c_{d_g}\gamma_g$ on the generators. Here
    $\gamma_g$ is conjugation in $P$. I derived this condition above.
* **Sanity check.** `Lnc3_v2_a.out` compares the complement/conjugacy
  count with the coset-stabiliser count on 20 binary and ternary cases.
  All 20 agree, with values 64, 512, 256, 486 and 128.
* **Claim (2).** `Lnc3_v2_a.out` finds:
  * 2 surjection classes for each $j$;
  * IdGroups $\{351,351\}$, $\{354,361\}$ and $\{364,364\}$;
  * $|R|=32$ in all six cases.

  A brute-force multiplicativity test of $\psi_q$ fails for 12 of the 16
  values of $q$; the 4 good $q$ form $Z_2(Q)$. This set matches the
  criterion in (8) exactly in all six cases.
* **Table (5).** `Lnc3_v2_b1.out` covers kernel indices 1–10 and
  `Lnc3_v2_b2.out` covers 11–14. Together they give 510 classes. The
  frequencies by base, for $\rho=4,8,16,32$, are:
  * $D_{16}$: 50, 64, 44, 16.
  * $SD_{16}$: 50, 63, 41, 16.
  * $Q_{16}$: 46, 66, 38, 16.

  These are exactly (5), and no case has $\rho\le1$.
* **Table (6).** `Lnc3_v2_c.out` gives 288 classes, with frequencies
  exactly as in (6). The minimum is $\rho=9$.
* **Table (1).** `Lnc3_v2_d0`–`d3` recount the lifts with
  `GroupHomomorphismByImages` and a generation test over all tuples in
  $Nt_i$, for every SmallGroup and every normal subgroup.
  * Order 32: 17 covers, all with $\rho=2$.
  * Order 64: 406 covers with $Q$ of class 3 and 17 of class 4. The
    frequencies are $\{2{:}140,\ 4{:}221,\ 8{:}50,\ 24{:}12\}$.
  * Order 243: 61 covers. The frequencies are $\{3{:}49,\ 6{:}12\}$.
  * Order 729: 2051 covers with $Q$ of class 3 and 85 of class 4.
    Summed over the three index ranges, the frequencies are
    $\{3{:}379,\ 6{:}180,\ 9{:}932,\ 18{:}66,\ 27{:}354,\ 54{:}189,\ 432{:}36\}$.

  All of this is identical to the note, and none of these covers has
  $\rho\le1$.

## Findings

1. **(cosmetic)** The scope sentence in "Relevance" is accurate. The result
   is a bounded, computer-assisted obstruction for these finite families only,
   and the note does not overclaim. The reference to the g21 class-two argument
   was not re-verified here.
2. **(cosmetic)** The naming of the revision logs is awkward:
   `Lnc3_rev_ver1_*.out` holds reruns of the `Lnc3_ver1_*.g` scripts. This
   is harmless.
3. **(cosmetic)** The rerun of claim (2) lists $SD_{16}$ as (361, 354). The
   note writes the multiset as 354, 361, which is the same multiset.

No counterexample was found, and no gaps remain.

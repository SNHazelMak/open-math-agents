# P2 independent verification

**Verdict: correct for Theorem P2.** No fatal or serious proof defect. The
empirical notes contain several errors; none is a premise of the theorem.
The central-automorphism identification is standard, but I did not find
the strict H2 bounds for general centres in the supplied results.

## Numbered findings

1. **Cosmetic (locality).** Replace “Everything in (C)” by “All the stated
   local bounds on $P$.” The propagation statement about *other* members
   uses an actual periodic orbit, not just LE at one group. The proof
   correctly invokes P1 on that orbit; the inference is not needed to
   deduce any bound on $P$.
2. **Fixable (census report).** There are **17**, not 18, qualifying
   noncyclic 2-groups: two at order 8 and three at each of orders 16, 32,
   64, 128 and 256. Six are abelian; `P2_check1.g` prints the census
   values for these and continues *before* recomputing Aut or testing LE.
   The eleven nonabelian groups are recomputed. The numbers
   $64,768,1536,3072,6144$ are $|\operatorname{Aut}^2(M_a)|$, **not**
   $|\operatorname{Aut}(M_a)|=|M_a|$. The proof itself uses the right
   iterate. The script header also advertises an explicit $X$ which is
   only built in the separate screen.
3. **Fixable (screen coverage).** `P2Stats.H` is cumulative: 17 general
   tests and **four** more in the $p$-group loop, not 21 additional
   $p$-groups. Those four ($D_8,M_2,M_3,M_4$) also occur in the general
   loop. The abelian “iff” in the table needs **noncyclic**, as in the
   code: $C_4$ already has a 2-group of automorphisms of smaller order.
   The heading “Abelian” should not be read as testing LE on every
   abelian group.
4. **Fixable (independence of screen).** The `big` prefilter is valid
   by (A), but `if big and not mu and not c2 then continue` precedes
   the computation of $A$. Hence the later `big and Size(A)<=n`
   check does **not** validate the prefilter on skipped groups. Likewise,
   `d.u <= d.homD` only compares orders, not the embedding itself.
   `P2General` does test the defining stabilizers, sizes, normality and
   commutativity of $X$ in the stated smaller range, not explicitly
   $[X,I]=1$. The screen checks (A1) and (B1) conditionally, but the
   single active (B1) test is $D_8$, not a non-elementary centre. `E=0`
   is acknowledged: there is no positive orbit-extremum test. The
   code excludes $A=D_8$ only in the equality branch, unlike LE, which
   would make the screen test a slightly larger set, not miss a candidate.
5. **Cosmetic (commutator sign).** With the stated left action and
   $b\in Z_2$, $x^{-1}c_b(x)=[b,x]=[x,b]^{-1}$. The use of $[x,b]$
   in §2 is harmless for membership and kernel tests, but this convention
   could be made explicit.

## Proof audit

6. **(A), valid.** The two trivial-action conditions give a normal kernel
   intersection. The displacement $x^{-1}\alpha(x)$ is a homomorphism
   into $Z$ killing $ZG'$, and conversely a map killing $Z$ has inverse
   shift obtained by negating it. The shifts therefore add and commute
   with the inner group. This is the standard correspondence (compare
   [Yadav, §2](https://arxiv.org/html/0803.4081v2#S2)). For $b\in Z_2$
   the commutator row is additive in both variables, has values in
   $Z\cap G'$, and vanishes identically precisely for $b\in Z$. Thus the
   claimed embedding and intersection follow. The cyclic pairing factors
   on both sides, with trivial radicals; the right factor is abelian
   by the same embedding. A cyclic target has at most $|M|$ homomorphisms
   from a finite abelian $M$, giving both inequalities of orders.
7. **Strict bounds, valid.** If $XI/I$ reaches the H2 bound it exhausts
   the outer group, so $X$ is central in $A=XI$. Its size then exceeds
   $|Z|$ since $|X\cap I|>1$. For (B), elements of $R=\Omega_1Z$ need
   not exhaust $Z$, but $R\le\Phi$ suffices for invertibility and addition
   of shifts. A commutator row valued in $R$ kills $G^pG'=\Phi$, so
   $T_1\cap I$ corresponds exactly to $B_1/Z$. The identical saturation
   argument uses $|T_1|=p^{dr}>p^n$ and yields $dr-u_1<n$; integrality
   gives the stated $+1$. Neither argument assumes a $p$-group of
   automorphisms.
8. **(C1), valid.** The two maxima give H2 and the second-order bound
   in LE. A cyclic predecessor chain cannot close (P1 §1), and $D_8$
   is fixed. Odd abelian groups have inversion; a repeated 2-primary
   summand admits the displayed order-three matrix. For distinct
   exponents [Hillar–Rhea, Thm 4.1](https://arxiv.org/html/math/0605185v1)
   gives exactly $2\sum_j(k-j)e_j-k$ for the log-order difference.
   Only $C_{2^a}\times C_2$ remains. For $a=2$ the two involutory shears
   do not commute and generate $D_8$ (the full order is eight).
   For $a\ge3$ the unit maps are central and noncyclic, the quotient
   has order four, and the shears still fail to commute. O2 §2 therefore
   gives strict second growth. O2 also eliminates all class-two cases
   directly or on the next step. At class at least three the two
   exceptions to [Müller / Singh–Garg](https://doi.org/10.1007/s00013-022-01792-4)
   are absent. For a prime centre the kernel on $V$ must then be all
   of $A$ by H2, and $A$ acts trivially on $Z$ by coprimality. This
   centralizes all $p^d$ shifts, contradicting H2. Elementary-centre
   propagation is exactly P1 §1.
9. **(C2–5), valid.** The generator rank of $W$ equals that of $P/Z$
   by the Frattini formula. A cyclic central quotient forces an abelian
   group. Applying this also to $P/Z$ gives $|P:Z_2|\ge p^2$ in
   class at least three. A missing order-$p$ central element in the
   Frattini subgroup splits off, forbidden by scaling for odd $p$;
   for a cyclic centre of order at least $p^2$ the order-$p$ elements
   are powers. Thus (B) applies where asserted, with its $dr>n$
   condition. The Hom formula follows factor by factor. Strict (A1)
   between powers of $p$ saves one factor $p$, giving (C5) after
   multiplication by $|P:Z_2|$ and use of
   $|\operatorname{Hom}(W,\Omega_1Z)|\ge p^{2r}$.

## Independent checks

10. `P2_ver1_census.out`: GAP 4.16.1 reran `P2_check1.g`; all 17
    output rows match, with `bad = 0`. An independent parse of the
    raw census including orders $2,4,3,9$ gives the same 17 candidates
    and no 3-group. The warning about loop globals in lambdas is also
    present in the original run and does not affect the result.
11. `P2_ver1.g` → `P2_ver1.out`: **VERIFIER PASS**. I computed Aut with
    **no prefilter** for all 693 groups of orders $1$–$64$, $81$, $125$,
    $243$, $343$ and $625$. I used distinct commutator rows on generators
    to count $Z_2/Z$ and $B_1/Z$, and counted elements of bounded order
    in $Z$ for the Hom factors of $(G/Z)^{ab}$. All row kernels and
    targets checked out, as did 308 cyclic-centre pairing tests. The
    lower bound on $|A|$ held even for the 203 cases in which it exceeded
    $|G|$. Direct elementwise enumeration for $|G|\le40$, $|A|\le5000$
    checked 176 shift groups $X$, including their centralization of $I$,
    and 55 first-layer shift groups, including both intersection counts.
    There were ten active (A1) cases, one active (B1) case, and no LE
    group. No counterexample to the theorem.
12. **Boundary controls.** GAP found equality instead of (A1) at
    `SmallGroup(16,8)` and `SmallGroup(24,8)` when the centre clause of
    H2 was dropped. For the former $|Z|=|Z_2:Z|=2$ and $|X|=4$;
    $|A|=16$ but $|Z(A)|=4$. It also gives $u_1=1<2=dr-n+1$ without
    the clause. In contrast $D_8$ attains (B1) with $u_1=2$.
    The condition $Z_2\ne Z$ in (A1) is likewise needed: for $S_3$
    both sides are one under H2.
13. `P2_ver1_screen.out`: the unmodified full `P2_screen.g` rerun
    finished **SCREEN PASS**, with the same counters as the original
    (1,023 Aut calls, 360 explicit general $X$ tests, 215 cyclic
    pairings, 135 Müller tests, 86 class-two checks and the conditional
    counts discussed above). This is useful finite evidence for the
    local lemmas, not a test of a nonconstant periodic orbit.

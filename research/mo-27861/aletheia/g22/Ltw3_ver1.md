# Ltw3 — verifier report 1 (independent)

**Verdict: correct.** Every step of §1–§4 was checked by hand. Independent GAP
counter-checks found no failure. Remarks below are cosmetic or Lean-level only.

## Proof audit

1. **§1 weak growth (correct).** $S=Z(X)[2]\le E$ because $ES$ is elementary.
   $I_E\cong E/(E\cap Z(X))=E/S$ is elementary because $c_x^2=c_{x^2}$. The copy
   $\{u_z\}\cong S$ in $\operatorname{Hom}(A,Z(X))$ is fixed by inner
   automorphisms, since they act on $M$ by postcomposition and fix $Z(X)$ pointwise.
   It therefore commutes with $I_E$, and the two meet trivially in the split
   coordinates. Their product has order $|E|$. The $(k-1)\dim S$ refinement is also right.
   *Strictness criterion:* an involution $\tau$ that fixes $S$ pointwise commutes
   with the copy of $\operatorname{Hom}(A,S)$. If it also centralizes $I_E$ and lies
   outside $I_E$, it lies outside the product, so the order doubles. An outer
   central shift that fixes $Z(X)$ satisfies all of this, since
   $c_{\tau(x)}=c_x$. Correct.
2. **§2 (correct).** I checked $Z(Y)=U\times W$ coordinatewise: $(m,b)$ is central
   iff $b\in C_B(M)\cap Z(B)$ and $m\in M^B$. $U\neq1$ because $M\ne1$ is normal,
   and $M\cap Z(Y)=U$. $W\ne1$ because $\operatorname{Inn}P$ is normal in $Y$ and
   centralizes $M$, and its central elements lie in $W$.
   * Case 1 ($U<M$): $UB=U\rtimes B$ is a proper subgroup. $\lambda$ kills $Z(Y)$
     and $B$, so it is nonzero on $M$. With $z\in W\le B$, $\tau$ moves $M$, so
     $\tau$ is outer.
   * Case 2 ($U=M$): $Y=M\times B$ and $W=Z(B)<B$. Then $MW=Z(Y)<Y$ and $z\in M$,
     and $\tau$ moves the normal factor $B$.
   In both cases $\lambda(z)=0$, so $\tau^2=1$. $\tau$ is a homomorphism because
   $z$ is central. It fixes $Z(Y)$ and is the identity on $Y/Z(Y)$. The hypothesis
   that $P$ is nonabelian is genuinely used: it gives $W\ne1$ in case 1. Nothing
   requires $F_A(Y)$ to be a 2-group.
3. **§3 (correct).** On a periodic orbit $a$ is constant. Abelian members of
   exponent greater than 2 are excluded because inversion makes §1 strict.
   Elementary abelian members of rank at least 2 are excluded because
   $\operatorname{Aut}\supseteq GL_2(2)$ has an element of order 3, while the next
   member must be a 2-group. That leaves only $1$ and $C_2$, and
   $F_A(C_2)=C_2^{k}$ is fixed only when $k=1$. If every member is nonabelian, each
   edge has a nonabelian 2-group predecessor (by periodicity), so §2 applies to
   every edge, which contradicts constancy of $a$.
4. **§4 (correct).**
   * $F_A(P\times T)=F_A(P)\times F_A(T)$ by coprimality.
   * Since $a$ is constant and the elementary 2-subgroups of the two direct factors
     add, $F_A(T_i)$ has odd order.
   * The odd-part-of-$\operatorname{Aut}P$ argument is correct. It uses shift
     displacement sets $\{1,z\}$, commutation with $\operatorname{Inn}P$, induction
     through squares, and odd order. The case $|P|>2$ is needed for the shift
     character, and the claim notes this. The argument duplicates `primaryTwo`.
   * If $\operatorname{Hom}(A,Z(T_i))\ne1$, inversion of that module commutes with
     postcomposition, so $\operatorname{Aut}T_{i+1}$ is even. This contradicts
     oddness of $F_A(T_{i+1})$, with indices taken cyclically. Hence
     $T_{i+1}\cong\operatorname{Aut}T_i$.
   * Because $P$ is constant, $T_1\not\cong T_0$. The $A=C_6$ odd-module case is
     handled correctly.
   * The D1(a) and Skeleton dependencies (`formula`, `step_nil`, `cancel`) are
     already proved.
5. **(fixable, Lean only)** The current statement of `Direct.PrimeReduction.nil_case`
   returns an abstract `H` and loses the fact that `H` is a Sylow subgroup of
   $T_0$. So `p ≠ 2` cannot be read off its statement. `twist_to_odd` needs a
   strengthened variant that keeps the `p : Pr T₀` witness. The claim says this
   explicitly. It is not a mathematical gap, because a nontrivial Sylow subgroup
   of an odd group has odd prime.
6. **(cosmetic)** In the claim's last bullet, "Sylow 2-subgroup of $N$ is trivial
   or $C_2$" should add: $C_2$ only when $\operatorname{Syl}_2(A)$ is cyclic.
   This is implied by §3, but it is not stated at that point.
7. **(cosmetic)** In §3, the sentence "would belong to the next 2-group" should say
   explicitly that this contradicts the next member being a 2-group.

## Independent computations (GAP 4.16.1, `timeout -s KILL 900`)

The library is [Ltw3_ver1_lib.g](Ltw3_ver1_lib.g). It realizes $F_A(X)$
**without the author's formula**: it takes the centralizer of
$\operatorname{Inn}(K\times1)$ in $\operatorname{Aut}(K\times X)$, for complete
groups $K$:

| $K$ | $K^{ab}$ |
|---|---|
| $S_3$ | $C_2$ |
| $\mathrm{Hol}(C_5)$ | $C_4$ |
| $\mathrm{Hol}(C_7)$ | $C_6$ |
| $S_3\times S_4$ | $C_2^2$ |

Completeness of each $K$ was checked. The 2-rank is computed in two ways, by the
subgroup lattice and by centralizer recursion. The script aborts if the two
disagree on any Sylow subgroup of order at most 128.

8. **Runs `d1`–`d4`** ([d1.out](Ltw3_ver1_d1.out) … [d4.out](Ltw3_ver1_d4.out)).
   * For all 2-groups $P$ with $|P|\le8$, and all four $K$, I checked
     $|\operatorname{Aut}(K\times P)|=|K|\cdot|\operatorname{Hom}(A,Z(P))|\cdot|\operatorname{Aut}P|$.
     Weak growth held with ties only at $C_2$ and at $C_2^2$, where $C_2^2\to S_4$.
   * The **second successor of $D_8$** was computed as a full
     $\operatorname{Aut}(K\times Y)$ for $A=C_2,C_4,C_6$. The ranks were $2,3,6$,
     so the step is strict.
   * The order-16 stage of these runs hit the 900 s kill. Generic
     `AutomorphismGroup` of $K\times Y$ with $|Y|=128$ is too slow.
9. **Runs `e1`–`e6`.** These use a direct semidirect construction, `FDirect`,
   cross-validated by IdGroup against the $\operatorname{Aut}(K\times P)$
   realization. The validation agreed in every case where it was attempted.
   * The $D_8$ ranks $2,3,6$ were reproduced.
   * `e4`: $P=M_{16}$ (`SmallGroup(16,6)`), $A=C_2$. Here $|Y|=32$ and
     $|F_A(Y)|=24576$, **not a 2-group**, with ranks $2,4,9$. This confirms that
     strictness does not need $F_A(Y)$ to be a 2-group.
   * `e6`: $A=C_2^2$ on 13 pairs with $|P|\le16$. Weak growth held with no ties.
   * The larger second-successor runs (`e1`–`e3`, `e5`) timed out at order 16 in
     the exact rank and automorphism computations. That coverage comes from the
     author's check 1 (163 strict pairs) and the screen (T2, 44 pairs).
10. **Runs `b`/`b2`** ([b2.out](Ltw3_ver1_b2.out)).
    * $F_A(P\times T)\cong F_A(P)\times F_A(T)$ held by IdGroup in 11 cases,
      including $A=C_6$ with $T=C_3$ and $T=C_9$, where
      $\operatorname{Hom}(A,Z(T))=C_3$.
    * In those odd-module cases, $\operatorname{Aut}F_A(T)$ was even, as §4
      predicts.
    * Inversion strictness held for $C_4$, $C_8$, $C_2\times C_4$ and $C_4\times C_4$.
    * $F_A(C_2)=C_2$ for $A=C_2,C_4,C_6$, and $C_2^2$ for $A=C_2^2$.
11. **Screen.** The independent screen passed and the dropped-hypothesis mutant was
    rejected. Since the observed rank gaps are large (at least 3 in my cases), the
    computations corroborate the inequality but cannot discriminate the exact
    "+1" constant. The proof itself carries that.

## Conclusion

The argument is short, elementary and complete. In particular, every nonconstant
twisted 2-orbit is excluded, and `L_twist` reduces to `L_odd`. The only needed
change is the Lean-level witness retention in item 5.

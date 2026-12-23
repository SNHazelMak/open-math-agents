# Round 11 NO — sceptic audit of review 2 / draft 2

**Model:** grok-4.7
**Object:** `r11_no/draft_2.md` as accepted by `r11_no/review_2.md` (verdict: accept).
**Auditor verdict:** accept. The three load-bearing claims below survive independent re-derivation. The review missed several compressed justifications; none is a counterexample. Order 4096 is closed only as a lower bound, and only given the priors in review issue 4. The original question stays open.

## Claims audited

The review's independent-proof list treats many lemmas as proved. The three that future rounds will cite as black boxes are:

1. **Theorem 18** (with Proposition 13): every witness has $|P|\ge 8192$.
2. **Lemma 17:** the order-four layer $|K|=|K_M|=4$ is impossible for both ranks of $C_4^2\times C_2^2$.
3. **Exclusion of $|K|=2$** in §5 (both ranks), including the terminal identity $(1+\kappa(v))a(h'_vJ)=\ell(v)\,d^4$.

Lemma 5 is not one of the three, but it is on the path to Proposition 13, so a gap there would hit claim 1. It is discussed under flags.

## Claim 1 — Theorem 18

The case split matches the residual list.

- Rows 1–6 and 8 are the common-plane cases of Lemma 2. Long case: Lemmas 4–5. Short case: Lemmas 7–10. I re-checked the inversion step that the review repaired: if $g_v$ inverts $h=[d,m_v]$ and $t^2$ centralizes $H$, then $m_v$ inverts $h$, so $[h,m_v]=h^{-2}$. With $h^2=l(hJ)s$ and $[h,m_v]=l(hJ)b(m_v)$ this is $b(m_v)=s$, not centralizing, unless $H$ is elementary (in which case $s=1$ and inversion is centralizing). The two readings agree. So $K_M\le\langle s\rangle$.
- Row 7 is Lemma 12. Mixed-rule descent is legal: Lemma 1 allows one isomorphism-invariant rule on the kernels and a different one on the three overgroups, provided they cut out the same subgroup of $D$. Here $R$ cuts out $K=K_M$ on the kernels and $[R(G_v),G_v]\Phi(R(G_v))$ cuts out $K$ on the overgroups.
- Row 9 is excluded inline in Lemma 2, not only by the r10 review. The numerical steps check: $|U|=16$, $|\Delta U|=8$, so $|U/\Delta U|=2$; successive quotients have order at most 2, hence $|\Delta^2U|\ge 4$ and $|\Delta^3U|\ge 2$; $|K_M|\le 4$ because $[H,M]J/J$ is one line and $H/J$ is elementary; thus $|K|=4$ and $K\cap J=1$.
- Rows 10–13: regular action excluded (below); $|Q|=8$ excluded (below); $|K|=2$ excluded (claim 3); $|K|=4$ excluded by Lemma 17 (claim 2). Row 11 has only the pair $(8,8)$, so it sits in the $|Q|=8$ branch. Rank-one images have order at most 4 because they land in $Z_0$ and $|\ker(\pi)\cap Z_0|=2$.

**Regular exclusion.** $Y\simeq C_4^2\times C_2^2$ has exponent 4, so $2Y\le Y[2]$ and $\pi^{-1}(O)=Y[2]$. Choose $y$ with $\delta_y(tB)\in O\setminus\langle h\rangle$ and $x$ with $\delta_x(tB)\notin O$. Then $b_0$ has order 2, $a_0$ has order 4, and $\pi(b_0),\pi(h_0)$ are independent, so $|\eta_y Y|=4$. Meanwhile $\langle a_0,h_0\rangle$ has order 8 inside $\eta_x Y$. Equal image orders fail. This uses r9 Lemma 4's dichotomy, which my GAP check confirms in dimension 4 (see below).

**$|Q|=8$.** $K_M=H\cap B$ has order 4 and is elementary. Injective images of $\eta_v$ kill the action on $Q$, so $K_M\le J$, impossible. Otherwise each $\eta_v Y$ is the full preimage in $Z_0[2]$ of the line $I_v$. Then $F,H$ are abelian of type $C_4\times C_2^2$, $X_0$ is abelian, and the three maximal subgroups of $H$ over $K_M$ have square subgroups of orders $1,2,2$ (GAP, below). Direct product with $F^2$, using $F^2\cap H^2=1$, gives square orders $2,4,4$ on the $C_v$.

The bound is therefore complete **given** round 9 NO Theorem 12 (minimum order 4096 and the order-4096 size restrictions), round 10 NO Theorem 8 ($C_8\times C_2^3$ excluded), and round 9 Lemma 3 ($\dim L\ge 2$). I did not re-audit those three priors. The review's issue 4 already says this. Dropping $\dim L\ge 2$ leaves a real extra linear profile; see the GAP section.

## Claim 2 — Lemma 17

$T=JK$ is central elementary of order 8 in $F$ by Lemmas 14–16. Since $F$ is elementary of order 16 and $K=[F,N]\ne 1$, one has $Z(N)\cap F=T$. Transport of the characteristic subgroup $Z(N)\cap N'$ gives $|C_H(M)|=8$. It contains $J$ because $J$ is central in $P$.

The compressed sentence "so $m_v$ centralizes all of $H$" is the step the review did not expand. It is valid, as follows. $H$ is elementary and $[H,M]=J$ is central, so $h\mapsto[h,m_v]$ is a homomorphism $H\to J$. Its kernel contains $C_H(M)$, which has index 2. The same inversion used in Lemma 5, now with $[d,t^2]\in K$ central and $t^2$ centralizing $H$, shows that $m_v$ centralizes $[d,m_v]$. The two directions whose classes $h_v$ lie outside the line $C_H(M)/J$ are independent in $V\simeq C_2^2$ (any two distinct nonzero vectors are). For those lifts the homomorphism kills a vector outside $C_H(M)$, so its kernel is all of $H$.

Those two lifts, together with $d,H,F$, generate $M$. The other generators centralize $H$, and $[H,F]=1$ by Lemma 16. Thus $K_M=[H,d]$. The homomorphism $H\to J$ for $d$ factors through a group of order 2, so $|K_M|\le 2$, against $|K_M|=4$.

No extra hypothesis $X=X_0$ is used, so row 13's pair $(4,8)$ is included.

## Claim 3 — exclusion of $|K|=2$

The setup through " $a,b$ independent" matches the rank count: exactly two scalar forms of rank four on each side forces $a\ne 0$ and exactly one of $c,c+b$ outside $\langle a\rangle$. The elementary-$\Delta U$ centralizer comparison (index-two abelian subgroup of $C_N(F)$, against rank at least four on $C_M(H)$) uses only that comparison and does not need $X=X_0$.

Rank-one cyclic case: square orders $2,4,4$ as in the $|Q|=8$ argument. Rank-two cyclic case: I recomputed the terminal identity independently.

Since $t^2$ centralizes $N$, $w_v=[t,m_v]$. Inversion and $\rho(m_v)=0$ give $w_v=h'_v d^{2\ell(v)}z_v$ with $z_v\in JK$ central elementary and $d^2$ centralizing $M$. Then $w_v^{g_v}=h'(h')^{2\kappa}d^{2\ell}z$ and $w_v^{-1}=h'(h')^2(d^4)^\ell d^{2\ell}z$, using $(h')^{-1}=h'(h')^2$ and $(d^2)^{-1}=d^2 d^4$ because $d^4\in J$ has order at most 2. Cancelling gives
$$
(1+\kappa(v))\,a(h'_vJ)=\ell(v)\,d^4
$$
in the first axis. Here $\kappa=1$ on two independent directions (where $a(h_v)\ne 0$) and $\kappa=0$ on the third. The right side therefore vanishes on a basis of $V$ if it is linear, hence everywhere; the left side on the third direction is $a(h'_vJ)\ne 0$ because $h'_vJ$ is independent of $h_v\in\ker a$ (they are $\delta_v(tB)$ and $\delta_v(dB)$, and rank two makes $\delta_v$ injective on $W/S$). If $d^4=0$ the right side vanishes anyway. Both subcases contradict.

Linearity of $\ell$: modulo $J$, $m\mapsto[t,m]$ is a homomorphism because $[X_*,M]\le J$, and $\ell$ is the $d^2$-coordinate. It kills $D$, so it factors through $V$.

## GAP spot-checks

Script `r11_no/audit_spot.g`, GAP 4.16.1, one run, under 10 minutes. Output:

- Dimension 4, invariant hyperplanes, equal positive ambient rank, no difference killing the hyperplane. Profiles $[r,\dim L,\dim S,\operatorname{rank}(pr)]$: rank 1 gives $(1,1,1,0)$ and $(1,2,2,0)$; rank 2 gives $(2,2,2,0)$ and $(2,3,1,1)$. After the cited bound $\dim L\ge 2$ this is exactly r9 Lemma 4: plane in both ranks, and one regular class. The regular profile has $\dim S=1$, as claimed.
- Dimension 5, rank 1, same filter: $(1,1,1,0)$ and $(1,2,2,0)$ only. After $\dim L\ge 2$ this is Lemma 2's row 6, with no further rank-one class.
- Maximal subgroups of $C_4\times C_2^2$ over an elementary subgroup of order 4: three of them, square-subgroup orders $1,2,2$, exactly one equal to $\Omega_1$. This is the $H$-side input to the orders $2,4,4$.
- Product formula $(hf)^2=h^2 f^2[f,h]^f$ whenever $[f,h]$ is central: all 14 groups of order 16, 3296 pairs, 0 failures. This is the missing product step in Lemma 14's claim that $X_0/T$ is elementary.
- In $C_4^2\times C_2^2$, $x\cdot s^2$ has order at most 2 whenever $x$ does: 1024 checks, 0 failures. This is the exponent-4 reason in Lemma 15.

I did not re-enumerate dimension-5 rank 2. The review's rerun of `planes.g` is the computational support for that half of Lemma 2; the hand proof (if $pr\ne 0$ then rank 2 on a 4-space, and the complement is 1-dimensional) did not show a missed profile once $\dim L\ge 2$.

## What the verifier missed

1. **Lemma 5, last sentence.** "$K_M\le\langle s\rangle$. This is impossible if $|K|=4$, and if $|K|=2$ we already saw that $H$ is elementary." The $|K|=2$ contradiction is not written. It is immediate: elementary $H$ forces $s=1$, so $K_M=1$. The review marked Lemmas 3–10 correct without this sentence.
2. **Lemma 17.** The review repeats the draft's "so" and does not record that $h\mapsto[h,m]$ is a homomorphism through an index-2 kernel. The step is true; the written proof is one sentence short. Supplied above.
3. **Lemma 15.** "Adding a double cannot affect this property" is true only because $\exp(Y)=4$. The review accepted the radical step without naming that hypothesis. GAP confirms it on the group in question.
4. **Lemma 14.** "$X_0/T$ is elementary ($F/T$ has order two and $H/J$ is elementary)" does not by itself control squares of products. The product formula above, plus $[H,F]\le J$ and $\Phi(F)\le T$, does. The review did not ask for this.
5. **Lemma 2, rank one.** The parenthetical "otherwise $p+r$ has rank two" does not exclude a single common image line. GAP finds the invariant faithful profile $(1,1,1,0)$ in dimensions 4 and 5. It dies only by $\dim L\ge 2$ from r9 Lemma 3, which is cited in §1 and not restated in the rank-one sentence. Future citations of Lemma 2 must keep that hypothesis. The review did not flag the extra profile.
6. **Scope, already in review issue 4, repeated because it is load-bearing.** Theorem 18 is not a self-contained closure. It needs r9 Theorem 12, r10 Theorem 8, and r9 Lemma 3. I did not re-prove them.
7. The review's "no issue of severity minor or higher" is slightly too clean. Items 1–5 are exposition or citation compressions, not false steps, so they do not move the verdict off accept. They should have been info notes.

No counterexample to a stated lemma was found. The `RevisionInverse` control correctly shows that $w_v=w_v^{-1}$ needs $F$ elementary; I did not rerun it.

## What is proved, and what is not

Proved, conditionally on the priors named above: no witness of order 4096, hence every witness has $|P|\ge 8192$. The original question (existence at arbitrary order) is untouched. No enumeration of groups of order 1024 or of extensions of order 4096 was done, here or in the draft.

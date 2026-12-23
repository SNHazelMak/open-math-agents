# Round 11 NO — review of draft 2

**Verdict: accept** (main claim of the draft: every witness has $|P|\ge 8192$, i.e. order 4096 is closed). The claim is a lower bound only; the draft explicitly does not claim a negative answer to MO 163306.

## Mechanical screen

All runs: GAP 4.16.1 (Cygwin), `gap -q -b`, each under 10 minutes.

1. **Generator scripts rerun** (outputs `v2_*.txt` in this directory):
   * `revision.g` → `v2_revision.txt`: identical to `revision.out` (regular class fails equal image orders, four plane classes pass, marked counts 128 / 128 / 288, 3,328 generator tests, the `RevisionInverse` control $(gt^{-2})^2=w^{-1}\ne w$ reproduced).
   * `planes.g` → `v2_planes.txt`: identical to `planes.out` (6,510 possibilities, 398 marked pairs, the four $(\dim L,\dim S,\mathrm{rank})$ patterns, 192 / 324 extra tests).
   * `regular.g` → `v2_regular.txt`: identical to `regular.out` (146 / 4,728 / 320 tables; 0 / 2,304 / 512 triples, all with the one-line pattern; 630 radical pairs, 256 projection lifts).
   * `small.g` → `v2_small.txt`: orders 16 and 32 identical; time-bounded prefixes at 64 and 128 (198 groups at 64; counter 5 at 128 is 6,528 vs 6,656 saved). No errors, no failures.
   * `layers.g` → `v2_layers.txt`: orders 32–128 identical; at order 256 this run reached 5,835 groups (saved run 6,114). No errors, no failures. The draft's "at least 5,936" is not reproduced here (issue 1).
2. **Evaluator**: no `.g` file in `r11_no` defines `Candidate()` (the draft is a disproof-type lower bound, not a witness), so `evolve/evaluate.ps1` does not apply.
3. **Earlier verifier scripts** (still valid for draft 2, whose Lemma 2 and §1 inputs are unchanged): `verify_lemma2.out` (Lemma 2 exhaustive over its finite configuration space, 0 bad) and `verify_lemmas.out` (orders 16–64 complete, 128/256 prefixes, 0 FAILS).
4. **New lemma screen** `verify2_lemmas.g` → `verify2_lemmas.out`. On every Case-2 marking (index-two $N$ and $M$ with $M\cap N=D$, $P/N\simeq C_2^2$, exterior involutions $g$) of the groups entered it tests: $C_v=F[N,g]$ for every exterior $g$ and $C_v\le D$; the Lemma 1 formula $R(G_v)=[C_v,N]\Phi(C_v)$ for every exterior involution; the shift $g\in M$ or $gt^{-2}\in M$ and $w=e^te$; under $D/F$ elementary with $\exp(N/F)=4$: $w\in F$, $m^2\in A\cap F$, $e^2\in J$, the Lemma 6 $E_0$ identity; for $t^4=1$ shifts $m^2=w^{-1}$, and $m^2=w$ when $F$ is elementary (Lemma 10); $X=X_0\sum C_v$, the $J$ identities, $KH=H\langle[[d,t],t],[d,t]^2\rangle$, $\Phi(D)\le T$, the direct sum for $U$; and counts of markings with $M\simeq N$.

   | order | IDs entered | groups used | markings | exterior involutions | good tests | $t^4=1$ shifts | $M\simeq N$ markings | FAILS |
   |---|---|---|---|---|---|---|---|---|
   | 16 | 1–14 (all) | 1 | 16 | 96 | 96 | 48 | 0 | 0 |
   | 32 | 1–51 (all) | 10 | 400 | 3,616 | 3,328 | 1,664 | 80 | 0 |
   | 64 | 1–260 (cap 150 s) | 81 | 7,232 | 103,712 | 84,544 | 44,480 | 568 | 0 |
   | 128 | 1–532 (cap) | 240 | 6,336 | 49,280 | 15,296 | 7,136 | 384 | 0 |
   | 256 | 1–862 (cap) | 217 | 5,424 | 47,104 | 1,536 | 1,536 | 344 | 0 |

   Result: **FAILS = 0**. Order 64 was capped at ID 261 (not complete). These tests check the general identities used by the lemmas; the lemmas' full order-4096 hypotheses cannot be realised at orders ≤256, so the screen is a consistency check, not a test of the final contradictions.

No mechanical failure.

## Numbered issues

1. **info** — §6, `layers.g` bullet: "at least 5,936 initial groups at order 256". My rerun reached 5,835. The draft already says that prefixes are machine-dependent and refer to saved runs; the wording is acceptable but could say "5,936 in the verifier's earlier run". No mathematical consequence.
2. **info** — §6, `small.g` bullet: the order-128 counter 5 depends on the time cap (6,528 here vs 6,656 saved). Same remark.
3. **info** — Lemma 15, last paragraph, "If nontrivial they coincide with $C$": this silently uses $H\simeq F$ (as derived subgroups of $M\simeq N$), so $\Phi(H)\ne1$ iff $\Phi(F)\ne1$; this matters because the next sentence uses $\Phi(F)\le\Phi(C_v)$. Correct, but one clause would make it explicit.
4. **info** — Theorem 18 depends on results not re-proved here: round 9 NO Theorem 12 (minimum order 4096 and Case 2 reduction), round 10 NO Theorem 8 (exclusion of $C_8\times C_2^3$), round 9 NO Lemma 4 (the plane/regular classification for $\dim W=4$), and r10 review II (row 9). These are recorded as proved in `CONTEXT.md` and earlier verifier rounds; I did not re-audit them in this round.
5. **info** — scope. The conclusion is $|P|\ge8192$. The draft correctly makes no claim about the original question at unrestricted order; no enumeration of $N$ or of extensions at order 4096 was performed (route B not attempted).

No issue of severity minor or higher was found.

## Independent proof check

I re-derived each step by hand. Notes on the steps I checked most carefully:

* **§1 inputs and Lemma 1.** Direct sum for $U$, $C_v/F=\eta_vY$, $|\Delta U|=|F/J|=|H/J|=|Q|$, $KH/H$, and the descent principle with different monotone rules on kernels and overgroups. Formula (1) now has an explicit derivation (previous issue 3 fixed).
* **Lemma 2** including the inline row-9 exclusion: correct.
* **Lemmas 3–10.** The $|K|=2$ case of Lemma 4 now uses explicit shifted lifts (previous issue 6 fixed). The inverse identity in Lemma 10 is now justified by $F$ elementary, $m_v^2=w_v^{-1}=w_v$ (previous issue 1 fixed); the control `RevisionInverse` shows the hypothesis is needed. Lemma 7's sentence $w_v\in F$ is present (previous issue 5).
* **Lemma 11.** In the moving-$Z$ branch:
  * $[F,P]\le KK_M$ central gives $[F,X]=1$ by the three-subgroup lemma.
  * $[J,D],[H,D]\le K\cap K_M=1$.
  * The inversion argument gives that $m_1$ centralizes $H$, hence $[N:C_N(F)]=2$.
  * $(f'_v)^{g_v}=[(a'_v)^{-1},ta'_v]=[a'_v,t]^{-1}=f'_v$.
  * The linear map $F/KK_M\to K$, $z\mapsto[z,n_0]$, is well defined on a plane ($\dim U_1=3$, $\dim Z^V=1$) and has a kernel line, so exactly one $[R(G_v),G_v]$ is trivial.
  
  All correct (previous issue 4 addressed).
* **Lemma 12.** $K_M=K$, $t^4\in J$ and the $E_0$-hyperplane contradiction are correct. In the remaining branch: $D_i=0$ on $U_1$, $r_i=0$, $w\ne0$ (a totally isotropic hyperplane of $W$ forces rank ≤2), $\dim Z=2$ (because $P_{v_0}\le Z$ and $\dim Z\le2$), $m=3$, $|K|=2$. The three distinct planes through $\langle w\rangle$ cover $U_1$, and the mixed-rule descent by $K=K_M$ is correct.
* **§5 regular exclusion.** $\pi^{-1}O=Y[2]$, $\eta_y b_0=-2b_0=0$, $|\eta_yY|=4$ against $|\eta_xY|\ge8$. In the plane case $S=O$ (since $S=[E,V]\le O$). The rank-two image order is four via the factorisation through $Y/Z_0[2]\simeq C_4\times C_2$. Correct.
* **$|Q|=8$.** Injective images kill the action on $Q$, so $K_M\le J$, a contradiction. Otherwise the three $H_v$ are the maximal subgroups over $K_M$, exactly one is $H[2]$, and the square orders are $2,4,4$. Correct.
* **Exclusion of $|K|=2$** (from r10 review III–IV):
  * $J$ is central elementary.
  * $[f,u]=[d,w][h,t]$.
  * The rank-four counts force $a,b$ independent.
  * Elementary $\Delta U$: $C_N(F)=D\langle t^2\rangle$ (index two, since $N/D\simeq C_4$), with an abelian subgroup of index two, so rank ≤2, against rank ≥4 on $C_M(H)$.
  * Cyclic rank one: square orders $2,4,4$.
  * Cyclic rank two: I recomputed the final identity $(1+\kappa(v))a(h'_v)=\ell(v)d^4$ from $w_v^{g_v}=w_v^{-1}$, using $h^2=a(h)$, $d^2\in Z(M)$ and $JK$ central elementary. It is correct, and so is the linear-vs-third-direction contradiction.
* **Lemma 14.** $R(G_v)\le T$ on a line with $C_v\le X_0$. $T/C$ is central elementary, so both secondary rules lie in $C$. Monotone descent then gives $K,J$ elementary and central in $N,M$. $H'\le\gamma_4(M)=[J,M]=1$. Correct.
* **Lemma 15.**
  * Radical step: three rank-two forms with pairwise distinct radical planes have a common radical line.
  * That line lies in $S$, and $Y[2]$ projects exactly onto $S$, so $f^2\in H$ and cyclic $F/J$ is excluded.
  * The square step: $m_v^2H\in TH/H$, the three squares sum into $TH/H\cap 2U=0$ (using $\Delta U$ elementary), so some $m_v^2\in J$; $A/J$ is central elementary.
  * Transport gives $\Phi(H),\Phi(F)\le C$, then descent by $C$.
  
  Correct (see issue 3).
* **Lemma 16.** I checked each step:
  * $[d^2,t]=f^2[f,d]\in C$;
  * $[d^2,m]=[[d,m],d]$, using $H$ elementary;
  * $t$-invariance gives $[H,d]$ fixed by $t$;
  * conjugating $[h,d]$ by $t$ gives $[h,f]=1$;
  * so $H$ centralizes $X_*$;
  * $J=[H,M]$ is fixed by $t$, hence central in $P=M\langle t\rangle$;
  * finally $K=[F,N]$ is central.
  
  Correct.
* **Lemma 17.**
  * $|C_H(M)|=8$, using transport of the central order-eight $T\le F$ and $K_M\ne1$.
  * $m_v$ centralizes $[d,m_v]$: inversion, $[d,t^{2}]\in K$ central, $H$ elementary.
  * Two of the three $h_v$ lie outside the line $C_H(M)/J$, so those $m_v$ centralize $H$.
  * $M=\langle d,H,F,m_x,m_y\rangle$ and $[H,F]=1$ give $K_M=[H,d]$ of order ≤2, against $|K_M|=4$.
  
  Correct.
* **Proposition 13 and Theorem 18.** The case split covers:
  * rows 1–8: Lemmas 5, 9, 10, 12;
  * row 9: r10 review II, also inline in Lemma 2;
  * rows 10–13: regular, then $|Q|=8$, then $|K|=2$, then $|K|=4$.
  
  Together with $C_8\times C_2^3$ excluded by r10 Thm 8, this matches the residual list in CONTEXT/r10 (rows 1–8, 12–13 after rows 9–11 and $|Q|=8$). Complete.

## Scope

The verified result is: **no witness of order 4096 exists, hence every witness has $|P|\ge8192$**, conditional only on the prior-round results listed in issue 4. The original question remains open.

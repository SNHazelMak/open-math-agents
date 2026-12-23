# L2c2 — Verifier report 1 (independent)

**Verdict: correct.** No fatal or serious gaps found. Only cosmetic/fixable wording issues.

## Scope of checking

I checked every step of §§1–7 by hand and ran four independent GAP scripts
(own constructions; I did not reuse the author's `L2pc`/`L2form`):

* `L2c2_v1_small.g/.out` — **exhaustive** SmallGroups search of all groups of
  order 64, 128, 256 with $P/\lambda_{d+1}(P)\cong H_{d,k}$ for
  $(d,k)\in\{(3,2),(4,2),(5,2),(6,2),(4,3),(5,3)\}$, with $H_{d,k}$ built as a
  semidirect product $\mathbb F_2^k\rtimes C_{2^d}$ (Jordan block). For each
  descendant: tree position, rank $2m$ of the commutator form on $N$ (computed as
  $|N:Z(N)|$), $|\mathrm{Aut}P|$, centre exponents. Result `BAD 0`.
* `L2c2_v2_build.g/.out` (+ `L2c2_v2_build_part1.out`) — presentation (2) built
  as an fp group from **all** $u$-invariant alternating forms (brute-force
  enumeration, not the author's $L$-formula) and both $\delta$, for
  $(D,k)=(4,3),(5,3),(5,4),(6,4),(6,5),(7,4),(8,3),(9,2)$; $p$-quotient order
  check, isomorphism-type count, gain vs (1), and §7 facts at order 4096.
* `L2c2_v3_next.g/.out` — second successor for two $E=2^{D-2}$ cases.
* `L2c2_v4_orbits.g/.out` — independent orbit computation of invariant forms
  under the group of all $f_{r,a}$, $2\le k\le 11$.

## Findings

1. **(verified) §1–2, tree structure.** $x^{2q}$ central, $K=\langle x^{2^D}\rangle$,
   and only $H_{D+1,k}$ continues: the argument $[y_i,y_j]^2=[y_i^2,y_j]=1$,
   $[y_k,x]^2=[y_k^2,x]=1$ inside the cyclic $\lambda_{D+1}(T)\cong C_4$ is sound.
   Exhaustively confirmed at orders 64/128/256: descendants of $H_{3,2}$ at order
   128 and 256 are exactly the three children of $H_{4,2}$ resp. $H_{5,2}$
   (128#131–133, 256#500–502); children of $H_{4,3}$ are 256#322–325 (four types).
   No other descendants exist. The realization of (2) via the quadratic-form
   cocycle and central product is correct; all forms × $\delta$ gave order
   $2^{D+k+1}$ in V2.
2. **(verified) §3 counting.** $|\mathrm{Aut}H_{D,k}|=2^{D+2k-1}$ (root gain $k-1$
   confirmed for six roots). Lift count: for each $(r,n,a)$ exactly one $\ell$,
   four lifts; $\delta'=\delta+b(v_k,n)$; $(r,a)\mapsto f_{r,a}$ is a
   homomorphism from a semidirect-product parameter group, so orbit–stabiliser
   gives (4). Formula (1) matched every case in V1 and V2 (k=2..5).
3. **(verified) §4 orbit sizes.** Number of forms of rank $2m>0$ is $2^{m-1}$ and
   orbit size $2^{\max(0,m-2)}$: V4 confirms for all $k\le 11$. Type counts 3
   ($k=2$) and $2k-2$ ($k=3,4,5$) confirmed by actual isomorphism testing in V2.
4. **(verified) §5.** The only $g=0$ child is $k=2,m=1$ (64#31, 128#133,
   256#502, and the order-4096 case in V2), each with centre exponent halving.
   Combined with P3 (1) this gives the first theorem.
5. **(verified) §6 observation.** Decomposition $Z(A)=\langle\zeta\rangle\times B$
   (element of maximal order in an abelian 2-group with unique top factor),
   the identity $f^2(t)^{E/4}=f(t)^{E/2}$, cancellation of the $i=1,2$ binomial
   terms (since $E/2-1$ odd) and Kummer bound $v_2\binom{E/2}{i}\ge e-1-v_2(i)\ge
   e-i+1$ for $i\ge3$ are all correct.
6. **(verified) §7.** (5) holds for all $r$ (including even $r$) since
   $(u^r-1)^3\in s^3R$ and $\langle y_4,y_5,z\rangle$ is elementary abelian fixed
   by $x^2$ when $k\le5$. Multiplier homomorphism to $(\mathbb Z/16)^\times$,
   the $E>2^{D-2}$ Frattini argument, centrality and order of $\zeta=\gamma^2$,
   $|Z(A)^{E/2}|=2$ and generation by $\gamma$ plus elements of order $\le8$
   all check. V2 at order 4096: (5) verified on all $r\in[0,31]$, $n\in N$;
   the 10 cases with $E=2^{D-2}$ ($k=5$ all eight, $k=4,\delta=1$) satisfy
   $\gamma^2\in Z(A)$, $|\gamma^2|=E=\exp Z(A)$, $|Z(A)^{E/2}|=2$, and
   $\langle\gamma,\Omega_{E/2}(A)\rangle=A$; the 11 cases with $E>2^{D-2}$ have
   $\exp(Z(A)\cap\Phi(A))=2^{D-2}<E$. V3: $[7,4,\delta=1]$ gives centre exponents
   $32,32,16$ and $[6,5,b=0,\delta=1]$ gives $16,16,8$ — the predicted halving.
7. **(fixable/cosmetic) Lean-facing remark.** "only the 2-group hypotheses on the
   first three successors are used" — the proof uses that $P$, $\mathrm{Aut}P$,
   $\mathrm{Aut}^2P$ are 2-groups (P3 (1) at the steps $P\to A$ and
   $A\to\mathrm{Aut}A$); i.e. the first **two** successors. Harmless overstatement.
8. **(cosmetic) §7, order of $f(x)$.** "By (5), $f(x)$ has order at most
   $2^{D-2}$" also uses $n^4=1$ for $n\in N$ / centrality of $x^8$; immediate.
9. **(cosmetic) §2 normalisation.** Choice of $R^+$ in $H$ is not
   characteristic (automorphisms send $v_1$ to $x^{2^{D-1}}a$), but since
   $x^{2^{D-1}}$ lifts centrally the form rank is independent of the choice;
   worth one sentence.
10. **(not re-verified, non-essential)** The ranking table, the ANUPQ marked run
    and the order-512 sample are search data outside the proof; V2 independently
    reproduces the order-4096 slice of the 22/20 Frattini split (11/10 at 4096).

No counterexample found. The algebraic proof is complete for the stated theorem
and the stronger $2\le k\le5$, $|P|\ge4096$ conclusion (with P3 and P8 as cited,
both previously verified).

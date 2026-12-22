# Round 10, YES track, draft 2: the symmetric ("Eisenstein") family, now with a K-moved branch

**Status.** No witness found. Nothing below claims an answer to the question.

New in draft 2:
- **Proposition A** is proved for every Case 2 group with $d(P)=3$, and checked by GAP on 595 groups. In such a group
  $D=M\cap\Phi(P)$ has index 2 in $\Phi(P)$ and depends only on $K=M\Phi(P)$. Consequently
  $\sigma(D)=D\iff\sigma(K)=K$ for every $\sigma\in\operatorname{Aut}(P)$.
- **Corollary B** shows that standard F1/F2 never occurs with $d(P)=3$, so it is disjoint from the nonabelian members
  of this family. This gives the scope argument that was missing in draft 1.
- **Lemma C** corrects the false "$A_4$" claim. The order-3 part of $\sigma$ acts on $N^{ab}$ as $A_4$, but only for a
  putative witness.
- The draft-1 claim that $\sigma(u)=u^{-1}$ moves $D$ is retracted. Proposition A shows that it fixes $D$.
- A new **K-moved** branch, in which $D$ is moved, was searched: 274 kernel pairs, all with $D$ moved, and no witness.
- All search drivers now reproduce their stored traces byte for byte. Every final $P$ now has its automorphism
  rechecked, and the separator statistics are corrected.

All files are in `aletheia/r10_yes/`:
- search scripts `sym_search.g` (versioned; the draft-1 original is kept as `sym_search_v1_draft1.g.txt`) and
  `sym_search_k.g` (K-moved);
- launcher `rerun.ps1`, drivers `t0.g`, `s1.g`–`s11.g`, outputs `rerun_*.out`, with the original traces in `s*.out`;
- candidates `cand_s6.g`–`cand_s10.g` with `.eval` files, plus `propA_check.g` and `propA_small.g` with their `.out`
  files.

## 0. Response to review_1

| # | Issue | Resolution |
|---|---|---|
| 1 | Unmodified drivers fail | `sym_search.g` now uses versioned defaults. If `WUI` is unbound, the historical v1 schedule is used ($w=1$, no twist draw, `Random([2..5])`, two-component tag); this is how `t0`, `s1` and `s2` were produced. If `OUTTAG` is unbound, nothing is written; this is how `s3`–`s5` were produced. `rerun.ps1` reran all eight **unmodified** drivers `t0,s1..s7`. Every trace (`Q`, `nosigma`, `R10best`, `FULLCHEAP`, `DONE` lines) is identical to the stored `.out`, and `cand_s6.g` and `cand_s7.g` were regenerated with unchanged SHA-256 hashes. |
| 2 | False separator attribution | Corrected in §3 using recomputed counts that agree with the reviewer's: 1,919 pairs separated by abelianization, 71 by $\lvert Z\rvert$, and 3 by the lower central series (2 in s2, 1 in s6). The "typical split" sentence is retracted; only 86 of the 1,919 abelianization-separated pairs have larger rank and smaller exponent on the $N$ side. |
| 3 | Symmetry on quotients | Every tested final $P$ now has a checked map $\sigma_P$ (`GroupHomomorphismByImages` plus `IsBijective`). Over t0 and s1–s11 the counts are 3,238 passes and 0 failures (`COUNTS` lines). The historical reduction $\langle g,\sigma g,\sigma^2 g\rangle$ is **not** claimed to be $\sigma$-invariant. The data rely only on the final check. New runs use `ORBCLOSE:=true`, which takes the full $\sigma$-orbit closure. |
| 4 | Protocol | The protocol is restated in §3 with the twist pool of each run. The relator sets are $\sigma$-closed lists of three images, not necessarily full orbits. `IsomorphismGroups` runs only after a 14/14 match and was never reached. |
| 5 | $a^2b^2$ is not a square | Lemma 1 now uses only $w\in\Phi(P)$. |
| 6 | "Non-standard" scope | Corollary B: no nonabelian member is standard, and more generally standard F1/F2 forces $d(P)\ge4$. The family is not standard *as a family*. Round 9 Theorem 5's twist clause could still apply to individual members; this was not checked. |
| 7 | $A_4$ claim; $u\mapsto u^{-1}$ | Both claims are retracted. Lemma C is correct and conditional on a witness. Proposition A(iv) shows that $u\mapsto u^{-1}$ fixes $D$, in agreement with the reviewer. |

## 1. The family

Let $F=F(a,b,u)$ be free, let $w\in\{1,\ a^2,\ [a,b],\ a^4,\ a^2b^2,\ [a,u]\}$ (indices 1–6 in `WUL`), and let $\sigma$
be the endomorphism
$$\sigma(a)=b,\qquad\sigma(b)=(ab)^{-1},\qquad\sigma(u)=uw.$$
Let $P$ be a finite 2-quotient of $F$ by a $\sigma$-closed relator set, possibly followed by central quotients. Each
tested $P$ is retained only if $\sigma$ induces an automorphism $\sigma_P$ of $P$, as checked in GAP. Put
$\nu:P\to C_2^2$ with $a\mapsto e_1$, $b\mapsto e_2$, $u\mapsto0$, and let $N=\ker\nu$. Put $\varphi:P\to C_4$ with
$a\mapsto\alpha$, $b\mapsto0$, $u\mapsto1$, and let $M=\ker\varphi$. Here $\alpha=2$ in the **K-fixed** branch
(draft 1) and $\alpha=1$ in the **K-moved** branch (new).

**Lemma 1 (cycling).** $\sigma_P(N)=N$, and $\sigma_P$ permutes the three maximal subgroups $G_i\supset N$
cyclically. Hence $G_1\cong G_2\cong G_3$.

*Proof.* Each listed $w$ lies in $\Phi(P)=P'P^2\le N$: $a^2$ and $a^4$ are squares, $a^2b^2$ is a product of squares,
and $[a,b]$ and $[a,u]$ are commutators. Hence $\nu\sigma=A\nu$ on generators, with
$A=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$, so $e_1\mapsto e_2\mapsto e_1+e_2\mapsto e_1$. This
gives $\sigma(N)=N$, and $\sigma$ cycles the three lines of $P/N$, which are the $G_i/N$. $\square$

**Lemma 2 (Case 2).** $MN=P$, so $P/D\cong C_4\times C_2^2$ with $D=M\cap N$.

*Proof.* $\varphi(u)=1$ and $N=\langle u\rangle\Phi(P)$, so $\varphi|_N$ is onto. Hence $\lvert N:D\rvert=4$ and
$\lvert P:D\rvert=16$. $\square$

In both branches $d(P)=3$: $P$ is generated by $a,b,u$, and $P/D$ needs three generators.

**Lemma 3 ($X\cong C_{2^k}^2$).** The image $X$ of $\langle a,b\rangle$ in $P^{ab}$ is a cyclic
$\mathbb Z[\omega]$-module, $\omega^2+\omega+1=0$. It is therefore $\cong\mathbb Z[\omega]/2^k\cong(\mathbb Z/2^k)^2$,
because 2 is inert in the PID $\mathbb Z[\omega]$. The proof is unchanged from draft 1; the reviewer confirmed it and
also gave an alternative proof via the irreducible socle layer.

### Proposition A (where $D$ sits when $d(P)=3$)

Let $P$ be a 2-group with normal subgroups $M,N$ satisfying $P/M\cong C_4$, $P/N\cong C_2^2$ and $MN=P$ (Case 2), and
suppose $d(P)=3$. Put $K=M\Phi(P)$ and $\varepsilon_K:P\to P/K\cong C_2$. Then:

1. $N\cap K=\Phi(P)$ and $D\le\Phi(P)$, with $\lvert\Phi(P):D\rvert=2$; indeed $D=M\cap\Phi(P)$.
2. There is a unique homomorphism $\theta_K:\Phi(P)\to C_2$ with $\theta_K(x^2)=\varepsilon_K(x)$ for all $x\in P$,
   and $D=\ker\theta_K$. In particular $D$ depends only on $K$: every $C_4$-kernel $M'\le K$ has
   $M'\cap\Phi(P)=D$.
3. If $K\ne K'$ are two such subgroups, then $\ker\theta_K\ne\ker\theta_{K'}$.
4. For $\sigma\in\operatorname{Aut}(P)$, $\sigma(D)=D$ if and only if $\sigma(K)=K$.

*Proof.*

1. $N\supseteq\Phi(P)$, and $\lvert P:\Phi\rvert=8$, $\lvert P:N\rvert=4$, so $\lvert N:\Phi\rvert=2$. If $N\le K$
   then $P=MN\le K$, which is impossible. So $N\cap K$ has index 2 in $N$ and contains $\Phi$, hence equals $\Phi$.
   Let $\varphi:P\to C_4$ have kernel $M$. Then $\varphi|_N$ is onto, because $N/D\cong NM/M=P/M$. Elements of
   $N\setminus\Phi=N\setminus K$ have odd $\varphi$-value, so they are not in $D$. Thus $D\le\Phi$,
   $D=M\cap\Phi$, and $\lvert\Phi:D\rvert=\lvert N:D\rvert/\lvert N:\Phi\rvert=2$.
2. For every $x$, $\varphi(x^2)=2\varphi(x)$, which depends only on $\varphi(x)\bmod2=\varepsilon_K(x)$. Here
   $K/M=2C_4$ because $K/M$ is the subgroup of order 2. So $\varphi(x^2)=2\varepsilon_K(x)$. For 2-groups,
   $\Phi(P)=\langle x^2\rangle$, since $[x,y]=x^{-2}(xy^{-1})^2y^2$. Therefore $\varphi(\Phi)\subseteq\{0,2\}$, and
   $\theta_K:=\tfrac12\varphi|_\Phi$ is a homomorphism with $\theta_K(x^2)=\varepsilon_K(x)$. It is unique because
   the squares generate $\Phi$, and it does not depend on the choice of $M$ inside $K$. Its kernel is
   $M\cap\Phi=D$.
3. $\theta_K-\theta_{K'}$ is a homomorphism sending $x^2\mapsto(\varepsilon_K+\varepsilon_{K'})(x)$. Since
   $K\ne K'$, some $x$ has $\varepsilon_K(x)\ne\varepsilon_{K'}(x)$. So the two homomorphisms differ. Both are
   nonzero homomorphisms to $C_2$, by part 1, so they have different kernels.
4. $\Phi$ is characteristic, and $\theta_K\circ\sigma^{-1}|_\Phi$ sends $x^2\mapsto\varepsilon_K(\sigma^{-1}x)
   =\varepsilon_{\sigma K}(x)$. Hence $\sigma(D)=\ker\theta_{\sigma K}$, and part 3 gives the equivalence. Note that
   $\sigma K=\sigma(M)\Phi$ comes from the $C_4$-kernel $\sigma(M)$. $\square$

*Check.* `propA_small.g` ran over all groups of order 32, 64 and 128 with $d(P)=3$ that have a $C_4$-kernel: 595
groups, 86 of them with more than one possible $K$, and 12,592 Case 2 pairs. It verified parts 1–3 with 0
violations. `propA_check.g` confirms parts 1–2 on `cand_s7`, which has $\lvert P\rvert=4096$.

**Corollary A′ (the two branches).** Suppose $\tau\in\operatorname{Aut}(P)$ fixes $N$ and acts with order 3 on
$P/\Phi\cong\mathbb F_2^3$, cycling the lines of $P/N$, and $d(P)=3$. Then exactly one of the four planes
complementary to $N/\Phi$ is $\tau$-invariant: the unique $\tau$-invariant complement $W$. The other three are cycled.

*Proof.* By Maschke's theorem there is a $\tau$-invariant complement $W$. The complements correspond to
$\operatorname{Hom}(W,N/\Phi)$, and the invariant ones to $\operatorname{Hom}_\tau(W,N/\Phi)=0$, because $W$ is a
nontrivial irreducible $\langle\tau\rangle$-module and $N/\Phi$ is trivial. $\square$

So by Proposition A(4), $D$ is $\tau$-fixed exactly when $K/\Phi=W$. In this family $W=\langle\bar a,\bar b\rangle$.
- **K-fixed** ($\alpha=2$): $\sigma$ fixes $D$. This is the draft-1 Lemma 4, now with a one-line proof, and it covers
  every $w$ and also $\sigma(u)=u^{-1}$. Round 5 YES (review_2, additional theorem) then forces a witness to have
  nonabelian $D$.
- **K-moved** ($\alpha$ odd): the $\sigma$-orbit of $D$ has length 3. Every cycling construction of rounds 7–9 had a
  $D$-fixing cycling automorphism, so none of them is of this kind, and the round 5 abelian-$D$ obstruction does not
  apply.

The search below confirms the K-moved case: 274 of 274 pairs reported `DMOVED` (`DFIX/DMOVED [0,209]` and `[0,65]`).

**Corollary B (standard F1/F2 needs $d(P)\ge4$).** Suppose a Case 2 pair has standard lifts $z,b,c$ of the generators
of $P/D\cong C_4\times C_2^2$, pairwise commuting as in round 9 YES §2, where $z$ commutes with $b$ and $c$, and $b$
and $c$ are commuting involutions. If $d(P)=3$, then $P$ is abelian.

*Proof.* By Proposition A(1), $D\le\Phi(P)$. The subgroup $\langle z,b,c\rangle D=P$, so $\langle z,b,c\rangle=P$ by
the Frattini property, and $P$ is abelian. $\square$

Hence no nonabelian member of this family, in either branch, is a standard F1/F2 instance. Round 9 Corollary 6 does
not apply to it, and the family is not reducible to standard F1/F2. The reviewer's example
$C_2^2\times C_4$ with $D=1$ is standard but abelian. Round 9 Theorem 5 also covers twisted pairs given by abstract
outer-action data; whether an individual member matches such data was **not** checked. That theorem could only exclude
more.

**Lemma C (corrected replacement for draft-1 "$A_4$").**

(i) $\sigma_P$ has order $3\cdot2^e$, and $\tau=\sigma_P^{2^e}$ has order 3 and still cycles the $G_i$.

(ii) If $(P,M,N)$ is a witness, then the group of automorphisms of $N^{ab}$ induced by $P$ and $\tau$ is isomorphic
to $A_4$.

*Proof.* (i) The kernel of $\operatorname{Aut}(P)\to\operatorname{GL}(P/\Phi)$ is a 2-group (Burnside; Gorenstein,
*Finite Groups*, Thm 5.1.4). $\sigma_P$ induces an element of order 3 on $P/\Phi$, namely $A\oplus1$, so
$\lvert\sigma_P\rvert=3\cdot2^e$. Then $\tau$ induces $A^{2^e}\in\{A,A^2\}$, which also cycles.

(ii) By round 8 Theorem 6 (CONTEXT: "faithful action of $P/N$ on $N^{ab}$"), $P/N=V\cong C_2^2$ embeds as $\bar V$ in
$\operatorname{Aut}(N^{ab})$. $\tau$ normalizes $\bar V$, because $\bar\tau\bar c_x\bar\tau^{-1}=\bar c_{\tau x}$. If
$\bar\tau$ centralized $\bar V$, then faithfulness would give $\tau(x)N=xN$ for all $x$, contradicting cycling. So
$\bar\tau$ has order 3 and acts nontrivially on $\bar V$, and $\bar V\langle\bar\tau\rangle\cong A_4$. $\square$

Without the witness hypothesis, (ii) can fail. The reviewer's $Q_8\times C_4$ example has $\sigma$ of order 6, and
$V$ acts trivially on the abelian $N$.

## 2. Search protocol (restated)

Each trial draws pool relators: `Random([2..5])` draws in v1 (`t0`, `s1`, `s2`) and `Random([2..6])` in v2. It adds
$a^8$ and $u^{16}$, deduplicates, and closes the set to three images. In v2 it also draws $w$ from the run's twist
pool. 149 of the 3,200 recorded draft-1 sets have fewer than four words.

Twist pools (`WUL` indices):

| Runs | Twist pool |
|---|---|
| t0, s1, s2 | $\{1\}$ |
| s3, s4, s6, s7, s8–s11 | $\{1..6\}$ |
| s5 | $\{2,3,5,6\}$ |

The class-$c$ 2-quotient $Q$ is kept if $4096\le\lvert Q\rvert\le2^{20}$ and $\sigma$ is an automorphism of $Q$. It
is then reduced by central elementary subgroups until $\lvert P\rvert\le8192$. For each $P$ the search compares 7
cheap invariants of $M$ and $N$, computes the 14 `EvInv` invariants only on a full cheap match, and calls
`IsomorphismGroups` only on a 14/14 match.

## 3. Results (all recomputed by `rerun.ps1`)

Rows with "≡" have traces identical to the stored draft-1 output.

| Run | Branch, reduction | Pairs | Final $\sigma_P$ OK / fail | First separator: ab / $\lvert Z\rvert$ / LCS | 4096-region pairs | Best |
|---|---|---|---|---|---|---|
| s1 ≡ | K-fixed, hist. | 348 | 348/0 | 348/0/0 | 4 | 5/7 |
| s2 ≡ | K-fixed, hist. | 252 | 252/0 | 248/2/2 | 15 | 6/7 |
| s3 ≡ | K-fixed, hist. | 378 | 378/0 | 366/12/0 | 18 | 6/7 |
| s4 ≡ (= s7) | K-fixed, hist. | 269 | 269/0 | 241/28/0 | 24 | 6/7 |
| s5 ≡ | K-fixed, hist. | 470 | 470/0 | 470/0/0 | 6 | 6/7 |
| s6 ≡ | K-fixed, hist. | 276 | 276/0 | 246/29/1 | 22 | 7/7, then 9/14 |
| s8 (new) | K-fixed, orbit-closed | 410 | 410/0 | 398/12/0 | 19 | 6/7 |
| s9 (new) | K-fixed, orbit-closed | 287 | 287/0 | 257/30/0 | 22 | 6/7 |
| s10 (new) | **K-moved**, orbit-closed | 209 | 209/0 | 209/0/0 | 0 | 4/7 |
| s11 (new) | **K-moved**, orbit-closed | 65 | 65/0 | 65/0/0 | 1 | 2/7 |

Notes on the table:
- "4096-region" counts pairs with $\lvert P\rvert=4096$, $\lvert N'\rvert=16$ and $\lvert N/N'\rvert=64$, the only
  region round 9 leaves open (`REGION4096` lines).
- Totals for s1–s6: 1,993 pairs, separated as 1,919 / 71 / 3, which matches the reviewer's replay. Totals for
  s8–s11: 971 further pairs.
- No pair in any run passed all 14 invariants.

Evaluator results (`evolve/evaluate.ps1`, `.eval` files):

| Candidate | $\lvert P\rvert$ | Score | Obstruction |
|---|---|---|---|
| `cand_s6` | 4096 | 19 | $N'\cong C_2^5$ elementary with $\lvert N/N'\rvert=32$, violating round 9 Thm 16 |
| `cand_s7` | 4096 | 77.5 | G-match 1.0, MN-match 0.5; $M^{ab}\cong C_4^2C_2^2\ne C_4C_2^4\cong N^{ab}$ |
| `cand_s8` | 8192 | 77.5 | G-match 1.0, MN-match 0.5; $M^{ab}=C_2^2C_4^2$ vs $N^{ab}=C_2^4C_4$ |
| `cand_s9` | 4096 | 19 | elementary $N'$ of order 32, violating round 9 Thm 16 |
| `cand_s10` | 4096 | 20 | K-moved; class 2 with $d(P)=3$, excluded by round 1 obstruction (C) |

The K-moved branch scored worse throughout. Its best pairs had class 2 and failed to match in rank and in $\lvert Z\rvert$
($M^{ab}=C_2C_4^2C_8$ vs $N^{ab}=C_2^5C_8$). This is an empirical observation only.

## 4. What is proved, what is missing

**Proved.**
- Lemmas 1–3.
- Proposition A, for all Case 2 groups with $d(P)=3$, not only this family. Its consequences are that
  $\sigma(D)=D\iff\sigma(K)=K$, and that $D\le\Phi(P)$ has index 2 there.
- Corollary A′, which splits every $d(P)=3$ cycling configuration into exactly one K-fixed kernel class and one
  orbit of three K-moved classes.
- Corollary B: standard F1/F2 forces $d(P)\ge4$, so this family is disjoint from it apart from abelian members.
- Lemma C, conditional on a witness for part (ii).

**Computational.** No witness among 2,964 checked-automorphism kernel pairs at $\lvert P\rvert\in\{4096,8192\}$,
including 131 in the open 4096 region and 274 in the new D-moved (K-moved) branch. The search is random and
incomplete.

**Retracted.**
- "$V\rtimes\langle\sigma\rangle\cong A_4$" in general.
- "$u\mapsto u^{-1}$ moves $D$".
- The "s6 only" lower-central-series claim.
- The "typical split" heuristic.

**Missing.** No family obstruction is proved. To close the K-fixed branch at $\lvert P\rvert=4096$ one needs a
systematic enumeration of $\sigma$-invariant quotients with $\lvert N'\rvert=16$ and $\lvert N/N'\rvert=64$. To close
it in general one needs a proof that $M^{ab}\not\cong N^{ab}$ or $\lvert Z(M)\rvert\ne\lvert Z(N)\rvert$, for example
by comparing transfers $V_{P\to N}$ and $V_{P\to M}$ using Lemma 3. The K-moved branch is the genuinely new region: it
is free of the round 5 abelian-$D$ obstruction, and the descent of round 7 Lemma 3 does not apply because $M$ moves.
It merits a dedicated enumeration with $d(N)\ge4$ and class at least 3 imposed.

